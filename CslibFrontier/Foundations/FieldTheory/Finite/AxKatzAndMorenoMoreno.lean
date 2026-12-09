/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PowerBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ax–Katz, Moreno–Moreno, and Kasami–Lin–Peterson Theorems Over All Finite Fields

This module proves sharp `q`-adic and `p`-adic zero-count divisibility theorems and matching
unit-exact extremal constructions for multivariate polynomial systems over every finite field `F`
(`|F| = q = p ^ f`), strictly without `Real`, `Complex`, or `p`-adic completion imports:

1. **Katz's theorem (1971) and Ax's theorem (1964):** For any system `P₁, …, Pᵣ` of polynomials in
   `n` variables over a finite field `F` of cardinality `q` with `(P i).totalDegree ≤ d i ≤ D`
   (`1 ≤ D`), `q ^ ((n - ∑ i, d i + D - 1) / D)` divides the exact number of common zeros in `Fⁿ`
   (`card_pow_dvd_ncard_common_zeros`), proved via X.-D. Hou's elementary Teichmüller and cyclic
   base-`q` digit-shift argument. Specializing to `r = 1` gives Ax's theorem
   `q ^ ((n + d - 1) / d - 1) ∣ #{x | eval x P = 0}` (`card_pow_dvd_ncard_eval_eq_zero`) and the
   matching Hamming-weight divisibility (`card_pow_dvd_ncard_eval_ne_zero`).
2. **Moreno–Moreno's `p`-weight theorem (1995):** Defining the Frobenius `p`-weight degree
   `pWeightDegree p P` via base-`p` digit sums (`pWeightDegree p P ≤ P.totalDegree`, while
   `pWeightDegree p (X v ^ p ^ a) = 1`), for `|F| = p ^ f` and `pWeightDegree p (P i) ≤ w i ≤ W`
   (`1 ≤ W`), `p ^ ((f * (n - ∑ i, w i) + W - 1) / W)` divides the number of common zeros
   (`prime_pow_dvd_ncard_common_zeros_of_pWeightDegree_le`), together with the `ZMod p`
   specialization (`zmod_prime_pow_dvd_ncard_common_zeros_of_pWeightDegree_le`), the Hamming-weight
   corollary (`prime_pow_dvd_ncard_eval_ne_zero_of_pWeightDegree_le`), and the unified
   Katz–Moreno–Moreno maximum valuation bound (`prime_pow_max_dvd_ncard_common_zeros`).
3. **Unit-exact norm-sum extremals & bidirectional incomparability:** For every finite field `F`,
   every `n : ℕ`, every `r ≥ 1`, and every positive degree/weight profile, explicit disjoint
   finite-field norm sums attain the exact `q`-adic exponent of Katz's theorem
   (`exists_common_zeros_exact_katz_valuation`) and—via `p`-linearized coordinate projections—the
   exact `p`-adic exponent of Moreno–Moreno's theorem
   (`exists_common_zeros_exact_morenoMoreno_valuation`). Explicit Frobenius diagonal forms
   (`exists_frobenius_morenoMoreno_beats_katz`) and extension-field quadratic norm forms
   (`exists_norm_katz_beats_morenoMoreno`) certify strict bidirectional incomparability.
4. **Kasami–Lin–Peterson (1968) exact `q`-ary Reed–Muller minimum weight & Warning's second theorem
   (1935):** Closes the `d ≥ q` regime over every finite field `F` with the unit-exact minimum
   nonzero count `kasamiLinPetersonWeight (Fintype.card F) n d`
   (`kasamiLinPetersonWeight_le_ncard_eval_ne_zero`,
   `exists_ncard_eval_ne_zero_eq_kasamiLinPetersonWeight`; cf. `Cslib.Code.minDist_reedMuller` for
   `d < q`) and deduces Warning's second theorem `q ^ (n - ∑ i, d i) ≤ #Z` for every nonempty
   common zero set (`card_pow_le_ncard_common_zeros`).

## Main definitions

* `Cslib.FieldTheory.Finite.frobeniusPWeight`: base-`p` digit-sum Frobenius weight of an exponent
  vector.
* `Cslib.FieldTheory.Finite.pWeightDegree`: Frobenius `p`-weight degree of a multivariate
  polynomial.
* `Cslib.FieldTheory.Finite.kasamiLinPetersonWeight`: exact minimum nonzero Hamming weight of
  degree-`≤ d` polynomials in `n` variables over a `q`-element finite field.

## Main results

* `Cslib.FieldTheory.Finite.pWeightDegree_le_totalDegree`,
  `Cslib.FieldTheory.Finite.pWeightDegree_X_pow_prime_pow`,
  `Cslib.FieldTheory.Finite.pWeightDegree_add_le`,
  `Cslib.FieldTheory.Finite.pWeightDegree_mul_le`: structural properties of `pWeightDegree`.
* `Cslib.FieldTheory.Finite.card_pow_dvd_ncard_common_zeros`,
  `Cslib.FieldTheory.Finite.card_pow_dvd_ncard_eval_eq_zero`,
  `Cslib.FieldTheory.Finite.card_pow_dvd_ncard_eval_ne_zero`: Katz's theorem (1971), Ax's
  theorem (1964), and Ax–McEliece Hamming-weight divisibility.
* `Cslib.FieldTheory.Finite.prime_pow_dvd_ncard_common_zeros_of_pWeightDegree_le`,
  `Cslib.FieldTheory.Finite.zmod_prime_pow_dvd_ncard_common_zeros_of_pWeightDegree_le`,
  `Cslib.FieldTheory.Finite.prime_pow_dvd_ncard_eval_ne_zero_of_pWeightDegree_le`,
  `Cslib.FieldTheory.Finite.prime_pow_max_dvd_ncard_common_zeros`: Moreno–Moreno's `p`-weight
  theorem (1995), `ZMod p` and Hamming-weight specializations, and unified `max` divisibility.
* `Cslib.FieldTheory.Finite.exists_common_zeros_exact_katz_valuation`,
  `Cslib.FieldTheory.Finite.exists_common_zeros_exact_morenoMoreno_valuation`,
  `Cslib.FieldTheory.Finite.exists_frobenius_morenoMoreno_beats_katz`,
  `Cslib.FieldTheory.Finite.exists_norm_katz_beats_morenoMoreno`: unit-exact norm-sum extremals
  and strict bidirectional separation between Katz and Moreno–Moreno.
* `Cslib.FieldTheory.Finite.kasamiLinPetersonWeight_le_ncard_eval_ne_zero`,
  `Cslib.FieldTheory.Finite.exists_ncard_eval_ne_zero_eq_kasamiLinPetersonWeight`,
  `Cslib.FieldTheory.Finite.card_pow_le_ncard_common_zeros`: Kasami–Lin–Peterson exact `q`-ary
  Reed–Muller minimum weight (1968) and Warning's second theorem (1935).

## References

* J. Ax, *Zeroes of polynomials over finite fields*, Amer. J. Math. 86 (1964), 255–261.
* N. M. Katz, *On a theorem of Ax*, Amer. J. Math. 93 (1971), 485–499.
* O. Moreno and C. J. Moreno, *Improvements of the Chevalley–Warning and the Ax–Katz theorems*,
  Amer. J. Math. 117 (1995), 241–244.
* X.-D. Hou, *A note on the proof of a theorem of Katz*, Finite Fields Appl. 11 (2005), 316–319.
* T. Kasami, S. Lin, and W. W. Peterson, *New generalizations of the Reed–Muller codes—Part I:
  Primitive codes*, IEEE Trans. Inform. Theory 14 (1968), 189–199.
* E. Warning, *Bemerkung zur vorstehenden Arbeit von Herrn Chevalley*, Abh. Math. Sem. Univ.
  Hamburg 11 (1935), 76–83.
-/

assert_not_exists Real

public section

namespace Cslib.FieldTheory.Finite

open Finset MvPolynomial

universe u

/-! ### Frobenius `p`-weight of monomials and multivariate polynomials -/

/-- The base-`p` Frobenius weight `∑ v, s_p(m v)` of a finitely supported exponent vector `m`,
where `s_p(e) = (Nat.digits p e).sum` is the sum of base-`p` digits of `e`. -/
@[expose] def frobeniusPWeight (p : ℕ) {σ : Type*} (m : σ →₀ ℕ) : ℕ :=
  m.sum fun _ e => (Nat.digits p e).sum

/-- The Frobenius `p`-weight degree `max_{m ∈ P.support} frobeniusPWeight p m` of a multivariate
polynomial `P` (`0` for the zero or constant polynomial). -/
@[expose] noncomputable def pWeightDegree (p : ℕ) {σ R : Type*} [CommSemiring R]
    (P : MvPolynomial σ R) : ℕ :=
  P.support.sup (frobeniusPWeight p)

section DigitSumHelpers

private def digitSum (p k : ℕ) : ℕ := (Nat.digits p k).sum

private theorem digitSum_zero (p : ℕ) : digitSum p 0 = 0 := by
  simp [digitSum]

private theorem digitSum_eq_mod_add_div {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    digitSum p k = k % p + digitSum p (k / p) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [digitSum_zero]
  · rw [digitSum, Nat.digits_def' (by omega) hk, List.sum_cons, ← digitSum]

private theorem digitSum_of_lt {p : ℕ} (hp : 2 ≤ p) {k : ℕ} (hk : k < p) :
    digitSum p k = k := by
  rw [digitSum_eq_mod_add_div hp k, Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hk,
    digitSum_zero, add_zero]

private theorem digitSum_le_self {p : ℕ} (hp : 2 ≤ p) : ∀ k : ℕ, digitSum p k ≤ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [digitSum_zero]
    · have hdiv_lt : k / p < k := Nat.div_lt_self hk (by omega)
      have hih := ih (k / p) hdiv_lt
      have hmod := Nat.mod_add_div k p
      have hmul : k / p ≤ p * (k / p) := Nat.le_mul_of_pos_left _ (by omega)
      rw [digitSum_eq_mod_add_div hp k]
      omega

private theorem digitSum_succ_le {p : ℕ} (hp : 2 ≤ p) :
    ∀ x : ℕ, digitSum p (x + 1) ≤ digitSum p x + 1 := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    have hdiv_eq := Nat.mod_add_div x p
    have hmod_lt : x % p < p := Nat.mod_lt x (by omega)
    by_cases hcarry : x % p + 1 = p
    · have hx_pos : 0 < x := by omega
      have hx1 : x + 1 = p * (x / p + 1) := by
        calc x + 1 = (x % p + 1) + p * (x / p) := by omega
          _ = p + p * (x / p) := by rw [hcarry]
          _ = p * (x / p + 1) := by ring
      have hlt : x / p < x := Nat.div_lt_self hx_pos (by omega)
      rw [hx1, digitSum_eq_mod_add_div hp (p * (x / p + 1)), Nat.mul_mod_right, zero_add,
        Nat.mul_div_right _ (by omega), digitSum_eq_mod_add_div hp x]
      have hih := ih (x / p) hlt
      omega
    · have hlt_p : x % p + 1 < p := by omega
      have hx1 : x + 1 = (x % p + 1) + p * (x / p) := by omega
      have hmod1 : (x + 1) % p = x % p + 1 := by
        rw [hx1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_p]
      have hdiv1 : (x + 1) / p = x / p := by
        rw [hx1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt_p, zero_add]
      rw [digitSum_eq_mod_add_div hp (x + 1), digitSum_eq_mod_add_div hp x, hmod1, hdiv1]
      omega

private theorem digitSum_add_le {p : ℕ} (hp : 2 ≤ p) :
    ∀ a b : ℕ, digitSum p (a + b) ≤ digitSum p a + digitSum p b := by
  suffices ∀ s a b : ℕ, a + b = s → digitSum p (a + b) ≤ digitSum p a + digitSum p b from
    fun a b => this (a + b) a b rfl
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b hs
    let ra := a % p
    let qa := a / p
    let rb := b % p
    let qb := b / p
    have ha : ra + p * qa = a := Nat.mod_add_div a p
    have hb : rb + p * qb = b := Nat.mod_add_div b p
    have hra : ra < p := Nat.mod_lt a (by omega)
    have hrb : rb < p := Nat.mod_lt b (by omega)
    rw [digitSum_eq_mod_add_div hp a, digitSum_eq_mod_add_div hp b]
    change digitSum p (a + b) ≤ (ra + digitSum p qa) + (rb + digitSum p qb)
    rcases Nat.eq_zero_or_pos (qa + qb) with hq0 | hq_pos
    · have hqa0 : qa = 0 := (Nat.add_eq_zero_iff.mp hq0).left
      have hqb0 : qb = 0 := (Nat.add_eq_zero_iff.mp hq0).right
      have hab : a + b = ra + rb := by
        have h1 : p * qa = 0 := by rw [hqa0, mul_zero]
        have h2 : p * qb = 0 := by rw [hqb0, mul_zero]
        omega
      rw [hab, hqa0, hqb0, digitSum_zero, add_zero, add_zero]
      by_cases hsum_lt : ra + rb < p
      · rw [digitSum_of_lt hp hsum_lt]
      · have hdecomp : ra + rb = (ra + rb - p) + p * 1 := by omega
        have hrem_lt : ra + rb - p < p := by omega
        rw [digitSum_eq_mod_add_div hp (ra + rb)]
        have hm : (ra + rb) % p = ra + rb - p := by
          conv_lhs => rw [hdecomp]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
        have hd : (ra + rb) / p = 1 := by
          conv_lhs => rw [hdecomp]
          rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hrem_lt, zero_add]
        rw [hm, hd, digitSum_of_lt hp (by omega : 1 < p)]
        omega
    · have hq_lt_s : qa + qb < s := by
        have hpqa : 2 * qa ≤ p * qa := Nat.mul_le_mul_right qa hp
        have hpqb : 2 * qb ≤ p * qb := Nat.mul_le_mul_right qb hp
        linarith
      have hih_q := ih (qa + qb) hq_lt_s qa qb rfl
      by_cases hsum_lt : ra + rb < p
      · have hab : a + b = (ra + rb) + p * (qa + qb) := by linarith
        have hm : (a + b) % p = ra + rb := by
          rw [hab, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsum_lt]
        have hd : (a + b) / p = qa + qb := by
          rw [hab, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hsum_lt, zero_add]
        rw [digitSum_eq_mod_add_div hp (a + b), hm, hd]
        omega
      · have hrem_lt : ra + rb - p < p := by omega
        have hab : a + b = (ra + rb - p) + p * (qa + qb + 1) := by
          have : ra + rb = (ra + rb - p) + p := by omega
          linarith
        have hm : (a + b) % p = ra + rb - p := by
          rw [hab, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
        have hd : (a + b) / p = qa + qb + 1 := by
          rw [hab, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hrem_lt, zero_add]
        rw [digitSum_eq_mod_add_div hp (a + b), hm, hd]
        have hsucc := digitSum_succ_le hp (qa + qb)
        omega

private theorem digitSum_mul_pow {p : ℕ} (hp : 2 ≤ p) (a : ℕ) :
    ∀ t : ℕ, digitSum p (a * p ^ t) = digitSum p a
  | 0 => by simp
  | t + 1 => by
    have hrew : a * p ^ (t + 1) = 0 + p * (a * p ^ t) := by rw [pow_succ]; ring
    rw [hrew, digitSum_eq_mod_add_div hp, Nat.add_mul_mod_self_left, Nat.zero_mod, zero_add,
      Nat.add_mul_div_left _ _ (by omega), Nat.zero_div, zero_add]
    exact digitSum_mul_pow hp a t

private theorem digitSum_sum_le {ι : Type*} {p : ℕ} (hp : 2 ≤ p) (s : Finset ι) (f : ι → ℕ) :
    digitSum p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, digitSum p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [digitSum_zero]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (digitSum_add_le hp _ _).trans (Nat.add_le_add_left ih _)

private theorem digitSum_mul_nat_le {p : ℕ} (hp : 2 ≤ p) (r a : ℕ) :
    digitSum p (r * a) ≤ r * digitSum p a := by
  induction r with
  | zero => simp [digitSum_zero]
  | succ r ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (digitSum_add_le hp _ _).trans (Nat.add_le_add_right ih _)

private theorem digitSum_mul_le {p : ℕ} (hp : 2 ≤ p) (a : ℕ) :
    ∀ b : ℕ, digitSum p (a * b) ≤ digitSum p a * digitSum p b := by
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [digitSum_zero]
    · have hdiv_lt : b / p < b := Nat.div_lt_self hb (by omega)
      have hb_eq : a * b = (b % p) * a + (a * (b / p)) * p ^ 1 := by
        have := Nat.mod_add_div b p
        calc a * b = a * (b % p + p * (b / p)) := by rw [this]
          _ = (b % p) * a + (a * (b / p)) * p ^ 1 := by ring
      calc digitSum p (a * b)
          ≤ digitSum p ((b % p) * a) + digitSum p ((a * (b / p)) * p ^ 1) := by
            rw [hb_eq]; exact digitSum_add_le hp _ _
        _ ≤ (b % p) * digitSum p a + digitSum p a * digitSum p (b / p) := by
            rw [digitSum_mul_pow hp _ 1]
            exact Nat.add_le_add (digitSum_mul_nat_le hp _ _) (ih (b / p) hdiv_lt)
        _ = digitSum p a * digitSum p b := by
            rw [digitSum_eq_mod_add_div hp b]; ring

private theorem digitSum_add_mul_pow {p : ℕ} (hp : 2 ≤ p) :
    ∀ (f a b : ℕ), b < p ^ f → digitSum p (b + p ^ f * a) = digitSum p b + digitSum p a
  | 0, a, b, hb => by
    have hb0 : b = 0 := by simpa using hb
    subst hb0; simp [digitSum_zero]
  | f + 1, a, b, hb => by
    have hb_div : b / p < p ^ f := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      simpa only [pow_succ] using hb
    have hrew : b + p ^ (f + 1) * a = b % p + p * (b / p + p ^ f * a) := by
      have := Nat.mod_add_div b p
      rw [pow_succ']
      linarith
    have hmod_lt : b % p < p := Nat.mod_lt b (by omega)
    rw [hrew, digitSum_eq_mod_add_div hp (b % p + p * (b / p + p ^ f * a)),
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmod_lt,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hmod_lt, zero_add,
      digitSum_add_mul_pow hp f a (b / p) hb_div, ← add_assoc, ← digitSum_eq_mod_add_div hp b]

private theorem digitSum_pow_sub_one {p : ℕ} (hp : 2 ≤ p) :
    ∀ f : ℕ, digitSum p (p ^ f - 1) = f * (p - 1)
  | 0 => by simp [digitSum_zero]
  | f + 1 => by
    have hp1 : 1 ≤ p ^ f := Nat.one_le_pow f p (by omega)
    have hrew : p ^ (f + 1) - 1 = (p - 1) + p ^ 1 * (p ^ f - 1) := by
      rw [pow_succ', pow_one, Nat.mul_sub_left_distrib, mul_one]
      have : p ≤ p * p ^ f := Nat.le_mul_of_pos_right p hp1
      omega
    rw [hrew, digitSum_add_mul_pow hp 1 (p ^ f - 1) (p - 1) (by rw [pow_one]; omega),
      digitSum_of_lt hp (by omega), digitSum_pow_sub_one hp f]
    ring

private theorem mul_sub_one_le_digitSum_of_pow_sub_one_dvd {p f : ℕ} (hp : 2 ≤ p) (hf : 1 ≤ f) :
    ∀ {u : ℕ}, 0 < u → (p ^ f - 1) ∣ u → f * (p - 1) ≤ digitSum p u := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu hdvd
    have hpf2 : 2 ≤ p ^ f := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ p ^ 1 := Nat.pow_le_pow_left hp 1
        _ ≤ p ^ f := Nat.pow_le_pow_right (by omega) hf
    by_cases hlt : u < p ^ f
    · have hge : p ^ f - 1 ≤ u := Nat.le_of_dvd hu hdvd
      have heq : u = p ^ f - 1 := by omega
      rw [heq, digitSum_pow_sub_one hp f]
    · let b := u % p ^ f
      let a := u / p ^ f
      have hb_lt : b < p ^ f := Nat.mod_lt u (by omega)
      have ha_pos : 0 < a := Nat.div_pos (by omega) (by omega)
      have hu_eq : b + p ^ f * a = u := Nat.mod_add_div u (p ^ f)
      rw [← hu_eq, digitSum_add_mul_pow hp f a b hb_lt]
      have hu'_pos : 0 < b + a := Nat.add_pos_right b ha_pos
      have hu'_lt : b + a < u := by
        have h2a : 2 * a ≤ p ^ f * a := Nat.mul_le_mul_right a hpf2
        linarith
      have hu'_dvd : (p ^ f - 1) ∣ (b + a) := by
        have hsub : u - (b + a) = (p ^ f - 1) * a := by
          have h2a : 1 * a ≤ p ^ f * a := Nat.mul_le_mul_right a (by omega)
          rw [Nat.sub_mul, one_mul, ← hu_eq]
          exact Nat.add_sub_add_left b (p ^ f * a) a
        have hd1 : (p ^ f - 1) ∣ (u - (b + a)) := ⟨a, hsub⟩
        obtain ⟨c, hc⟩ := hdvd
        obtain ⟨d, hd⟩ := hd1
        refine ⟨c - d, ?_⟩
        have hcd : (p ^ f - 1) * d ≤ (p ^ f - 1) * c := by omega
        have hd_le_c : d ≤ c := le_of_mul_le_mul_left hcd (by omega)
        rw [Nat.mul_sub_left_distrib, ← hc, ← hd]
        omega
      exact (ih (b + a) hu'_lt hu'_pos hu'_dvd).trans (digitSum_add_le hp b a)

end DigitSumHelpers

/-- The Frobenius `p`-weight degree of `P` is at most `P.totalDegree` (`2 ≤ p`). -/
theorem pWeightDegree_le_totalDegree {p : ℕ} (hp : 2 ≤ p) {σ R : Type*} [CommSemiring R]
    (P : MvPolynomial σ R) :
    pWeightDegree p P ≤ P.totalDegree := by
  rw [pWeightDegree, MvPolynomial.totalDegree]
  refine Finset.sup_mono_fun fun m _ => ?_
  rw [frobeniusPWeight, Finsupp.sum, Finsupp.sum]
  exact Finset.sum_le_sum fun v _ => digitSum_le_self hp (m v)

/-- Every pure Frobenius power `(X v) ^ (p ^ a)` over a nontrivial semiring has `pWeightDegree = 1`.
-/
theorem pWeightDegree_X_pow_prime_pow {p : ℕ} (hp : 2 ≤ p) {σ R : Type*} [CommSemiring R]
    [Nontrivial R] (v : σ) (a : ℕ) :
    pWeightDegree p ((X v : MvPolynomial σ R) ^ (p ^ a)) = 1 := by
  classical
  have hX : ((X v : MvPolynomial σ R) ^ (p ^ a)) = monomial (Finsupp.single v (p ^ a)) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  rw [hX, pWeightDegree, MvPolynomial.support_monomial, ite_eq_right one_ne_zero,
    Finset.sup_singleton, frobeniusPWeight, Finsupp.sum_single_index (by simp), ← digitSum]
  have h1 : digitSum p (1 * p ^ a) = 1 :=
    (digitSum_mul_pow hp 1 a).trans (digitSum_of_lt hp (by omega : 1 < p))
  rwa [one_mul] at h1

/-- Ultrametric subadditivity of `pWeightDegree` under addition. -/
theorem pWeightDegree_add_le (p : ℕ) {σ R : Type*} [CommSemiring R]
    (P Q : MvPolynomial σ R) :
    pWeightDegree p (P + Q) ≤ max (pWeightDegree p P) (pWeightDegree p Q) := by
  classical
  rw [pWeightDegree]
  exact (Finset.sup_mono MvPolynomial.support_add).trans Finset.sup_union.le

private theorem frobeniusPWeight_add_le {p : ℕ} (hp : 2 ≤ p) {σ : Type*} (m₁ m₂ : σ →₀ ℕ) :
    frobeniusPWeight p (m₁ + m₂) ≤ frobeniusPWeight p m₁ + frobeniusPWeight p m₂ := by
  classical
  let S := m₁.support ∪ m₂.support
  have hsub : (m₁ + m₂).support ⊆ S := Finsupp.support_add
  have hs1 : frobeniusPWeight p m₁ = ∑ v ∈ S, digitSum p (m₁ v) :=
    Finsupp.sum_of_support_subset m₁ subset_union_left _ fun _ _ => digitSum_zero p
  have hs2 : frobeniusPWeight p m₂ = ∑ v ∈ S, digitSum p (m₂ v) :=
    Finsupp.sum_of_support_subset m₂ subset_union_right _ fun _ _ => digitSum_zero p
  have hs12 : frobeniusPWeight p (m₁ + m₂) = ∑ v ∈ S, digitSum p ((m₁ + m₂) v) :=
    Finsupp.sum_of_support_subset (m₁ + m₂) hsub _ fun _ _ => digitSum_zero p
  rw [hs12, hs1, hs2, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v _ => digitSum_add_le hp (m₁ v) (m₂ v)

/-- Subadditivity of `pWeightDegree` under multiplication (`2 ≤ p`). -/
theorem pWeightDegree_mul_le {p : ℕ} (hp : 2 ≤ p) {σ R : Type*} [CommSemiring R]
    (P Q : MvPolynomial σ R) :
    pWeightDegree p (P * Q) ≤ pWeightDegree p P + pWeightDegree p Q := by
  classical
  rw [pWeightDegree, Finset.sup_le_iff]
  intro m hm
  have hne : (P * Q).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_mul] at hne
  obtain ⟨⟨m₁, m₂⟩, hmem_anti, hmul_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hm_eq : m₁ + m₂ = m := Finset.mem_antidiagonal.mp hmem_anti
  have hm₁ : m₁ ∈ P.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hmul_ne)
  have hm₂ : m₂ ∈ Q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hmul_ne)
  rw [← hm_eq]
  exact (frobeniusPWeight_add_le hp m₁ m₂).trans
    (Nat.add_le_add (Finset.le_sup hm₁) (Finset.le_sup hm₂))

/-! ### Katz (1971), Ax (1964), and Moreno–Moreno (1995) over every finite field -/

section TeichmullerAndHou

private theorem multiplicity_mul_of_pos {p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) :
    multiplicity p (a * b) = multiplicity p a + multiplicity p b := by
  have hfin_a := Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, ha⟩
  have hfin_b := Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, hb⟩
  have hfin_ab := Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, Nat.mul_pos ha hb⟩
  rw [← ENat.natCast_inj, ENat.natCast_add, ← hfin_a.emultiplicity_eq_multiplicity,
    ← hfin_b.emultiplicity_eq_multiplicity, ← hfin_ab.emultiplicity_eq_multiplicity]
  exact hp.emultiplicity_mul

private theorem multiplicity_prod_of_pos {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (f : ι → ℕ) (hpos : ∀ i ∈ s, 0 < f i) :
    multiplicity p (∏ i ∈ s, f i) = ∑ i ∈ s, multiplicity p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, sum_empty]
    have hfin := Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, zero_lt_one⟩
    rw [← ENat.natCast_inj, ← hfin.emultiplicity_eq_multiplicity, hp.emultiplicity_one,
      ENat.natCast_zero]
  | @insert a s ha ih =>
    have ha_pos : 0 < f a := hpos a (mem_insert_self a s)
    have hs_pos : 0 < ∏ i ∈ s, f i := Finset.prod_pos fun i hi => hpos i (mem_insert_of_mem hi)
    rw [prod_insert ha, sum_insert ha, multiplicity_mul_of_pos hp ha_pos hs_pos,
      ih (fun i hi => hpos i (mem_insert_of_mem hi))]

private theorem sub_one_mul_multiplicity_multinomial {α : Type*} {p : ℕ} (hp : p.Prime)
    (s : Finset α) (k : α → ℕ) :
    (p - 1) * multiplicity p (Nat.multinomial s k) + digitSum p (∑ i ∈ s, k i) =
      ∑ i ∈ s, digitSum p (k i) := by
  have hspec := Nat.multinomial_spec s k
  have hprod_pos : 0 < ∏ i ∈ s, (k i).factorial :=
    Finset.prod_pos fun i _ => Nat.factorial_pos (k i)
  have hmult_pos : 0 < Nat.multinomial s k := Nat.multinomial_pos s k
  have hm_eq : multiplicity p (∏ i ∈ s, (k i).factorial) +
      multiplicity p (Nat.multinomial s k) = multiplicity p (∑ i ∈ s, k i).factorial := by
    rw [← multiplicity_mul_of_pos hp hprod_pos hmult_pos, hspec]
  rw [multiplicity_prod_of_pos hp s _ (fun i _ => Nat.factorial_pos (k i))] at hm_eq
  have hmul := congrArg ((p - 1) * ·) hm_eq
  rw [mul_add, Finset.mul_sum, hp.sub_one_mul_multiplicity_factorial, ← digitSum] at hmul
  have hfac_each : ∀ i ∈ s,
      (p - 1) * multiplicity p (k i).factorial + digitSum p (k i) = k i := fun i _ => by
    rw [hp.sub_one_mul_multiplicity_factorial, ← digitSum]
    have hle : digitSum p (k i) ≤ k i := digitSum_le_self hp.two_le (k i)
    omega
  have hsum_each : (∑ i ∈ s, (p - 1) * multiplicity p (k i).factorial) +
      ∑ i ∈ s, digitSum p (k i) = ∑ i ∈ s, k i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hfac_each
  have hN_le : digitSum p (∑ i ∈ s, k i) ≤ ∑ i ∈ s, k i :=
    digitSum_le_self hp.two_le _
  omega

/-- Reduced exponent modulo `a ^ q = a` on a finite field of size `q`. -/
private def redExp (q n : ℕ) : ℕ :=
  if n = 0 then 0 else (n - 1) % (q - 1) + 1

private theorem redExp_zero (q : ℕ) : redExp q 0 = 0 := rfl

private theorem redExp_le {q n : ℕ} (hq : 1 < q) : redExp q n ≤ q - 1 := by
  by_cases hn : n = 0
  · simp [redExp, hn]
  · simp only [redExp, hn, ↓reduceIte]
    have hlt := Nat.mod_lt (n - 1) (show 0 < q - 1 by omega)
    omega

private theorem pow_redExp_eq {K : Type*} [Field K] [Fintype K] (a : K) (n : ℕ) :
    a ^ redExp (Fintype.card K) n = a ^ n := by
  by_cases hn : n = 0
  · simp [redExp, hn]
  · simp only [redExp, hn, ↓reduceIte]
    by_cases ha : a = 0
    · subst ha
      rw [zero_pow (by omega), zero_pow hn]
    · have hq : 1 < Fintype.card K := Fintype.one_lt_card
      have hpow1 : a ^ (Fintype.card K - 1) = 1 := FiniteField.pow_card_sub_one_eq_one a ha
      have hdiv : n = (Fintype.card K - 1) * ((n - 1) / (Fintype.card K - 1)) +
          ((n - 1) % (Fintype.card K - 1) + 1) := by
        have := Nat.div_add_mod (n - 1) (Fintype.card K - 1)
        omega
      conv_rhs => rw [hdiv, pow_add, pow_mul, hpow1, one_pow, one_mul]

private theorem redExp_mod_eq {q : ℕ} (c : ℕ) :
    redExp q c % (q - 1) = c % (q - 1) := by
  unfold redExp
  split_ifs with hc
  · subst hc; simp
  · have hdiv := Nat.mod_add_div (c - 1) (q - 1)
    have hc_eq : c = ((c - 1) % (q - 1) + 1) + (q - 1) * ((c - 1) / (q - 1)) := by omega
    conv_rhs => rw [hc_eq]
    rw [Nat.add_mul_mod_self_left]

private theorem redExp_eq_of_le_of_mod_eq {q r c : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ q - 1) (hc : 1 ≤ c)
    (hmod : c % (q - 1) = r % (q - 1)) : redExp q c = r := by
  unfold redExp
  rw [ite_eq_right (by omega : c ≠ 0)]
  have hdiv_c := Nat.mod_add_div (c - 1) (q - 1)
  have hrem_lt : (c - 1) % (q - 1) < q - 1 := Nat.mod_lt _ (by omega)
  have hc1 : c = ((c - 1) % (q - 1) + 1) + (q - 1) * ((c - 1) / (q - 1)) := by omega
  by_cases hrm_eq : r = q - 1
  · rw [hrm_eq, Nat.mod_self] at hmod
    have hmod2 : ((c - 1) % (q - 1) + 1) % (q - 1) = 0 := by
      conv_lhs at hmod => rw [hc1]
      rwa [Nat.add_mul_mod_self_left] at hmod
    have hle : (c - 1) % (q - 1) + 1 ≤ q - 1 := by omega
    rcases eq_or_lt_of_le hle with heq | hlt
    · omega
    · rw [Nat.mod_eq_of_lt hlt] at hmod2; omega
  · have hr_lt : r < q - 1 := by omega
    rw [Nat.mod_eq_of_lt hr_lt] at hmod
    conv_lhs at hmod => rw [hc1]
    rw [Nat.add_mul_mod_self_left] at hmod
    by_cases htop : (c - 1) % (q - 1) + 1 = q - 1
    · rw [htop, Nat.mod_self] at hmod
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hmod
      exact hmod

/-- Hou's (2005) `ℓ`-th cyclic base-`q` shifted weight `W_ℓ(k)` (`q = p ^ f`). -/
private def houWeight (p f : ℕ) (ℓ : Fin f) (k : ℕ) : ℕ :=
  ((Nat.digits (p ^ f) k).map fun a => redExp (p ^ f) (p ^ ℓ.val * a)).sum

private theorem houWeight_zero (p f : ℕ) (ℓ : Fin f) : houWeight p f ℓ 0 = 0 := by
  simp [houWeight]

private theorem houWeight_eq_mod_add_div {p f : ℕ} (hp : 2 ≤ p) (hf : 1 ≤ f)
    (ℓ : Fin f) (k : ℕ) :
    houWeight p f ℓ k =
      redExp (p ^ f) (p ^ ℓ.val * (k % p ^ f)) + houWeight p f ℓ (k / p ^ f) := by
  have hq : 1 < p ^ f := by
    calc 1 < p ^ 1 := by rw [pow_one]; omega
      _ ≤ p ^ f := Nat.pow_le_pow_right (by omega) hf
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [houWeight_zero, redExp_zero]
  · rw [houWeight, Nat.digits_def' hq hk, List.map_cons, List.sum_cons, ← houWeight]

private theorem houWeight_eq_zero_iff {p f : ℕ} (hp : 2 ≤ p) (hf : 1 ≤ f)
    (ℓ : Fin f) (k : ℕ) : houWeight p f ℓ k = 0 ↔ k = 0 := by
  have hq : 1 < p ^ f := by
    calc 1 < p ^ 1 := by rw [pow_one]; omega
      _ ≤ p ^ f := Nat.pow_le_pow_right (by omega) hf
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [houWeight_zero]
    · rw [houWeight_eq_mod_add_div hp hf ℓ k]
      constructor
      · intro h0
        have h1 : redExp (p ^ f) (p ^ ℓ.val * (k % p ^ f)) = 0 := by omega
        have h2 : houWeight p f ℓ (k / p ^ f) = 0 := by omega
        have hdiv0 : k / p ^ f = 0 := (ih (k / p ^ f) (Nat.div_lt_self hk hq)).mp h2
        have hmod0 : p ^ ℓ.val * (k % p ^ f) = 0 := by
          by_contra hne
          simp only [redExp, hne, ↓reduceIte] at h1
          omega
        have hp_pos : 0 < p ^ ℓ.val := Nat.pow_pos (by omega)
        have hrem0 : k % p ^ f = 0 := by
          rcases mul_eq_zero.mp hmod0 with h | h
          · omega
          · exact h
        have := Nat.mod_add_div k (p ^ f)
        rw [hrem0, hdiv0] at this
        omega
      · intro hk0; omega

private theorem houWeight_mod_eq {p f : ℕ} (hp : 2 ≤ p) (hf : 1 ≤ f)
    (ℓ : Fin f) : ∀ k : ℕ, houWeight p f ℓ k % (p ^ f - 1) = (p ^ ℓ.val * k) % (p ^ f - 1) := by
  have hq : 2 ≤ p ^ f := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ p ^ 1 := Nat.pow_le_pow_left hp 1
      _ ≤ p ^ f := Nat.pow_le_pow_right (by omega) hf
  set m := p ^ f - 1
  have hm1 : 1 ≤ m := by omega
  have hq_eq : p ^ f = m + 1 := by omega
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [houWeight_zero]
    · rw [houWeight_eq_mod_add_div hp hf ℓ k, Nat.add_mod, redExp_mod_eq,
        ih (k / p ^ f) (Nat.div_lt_self hk (by omega)), ← Nat.add_mod]
      have hk_decomp : p ^ ℓ.val * k =
          (p ^ ℓ.val * (k % p ^ f) + p ^ ℓ.val * (k / p ^ f)) +
            m * (p ^ ℓ.val * (k / p ^ f)) := by
        have hmd := (Nat.mod_add_div k (p ^ f)).symm
        calc p ^ ℓ.val * k = p ^ ℓ.val * (k % p ^ f + p ^ f * (k / p ^ f)) := by rw [← hmd]
          _ = p ^ ℓ.val * (k % p ^ f + (m + 1) * (k / p ^ f)) := by rw [hq_eq]
          _ = (p ^ ℓ.val * (k % p ^ f) + p ^ ℓ.val * (k / p ^ f)) +
                m * (p ^ ℓ.val * (k / p ^ f)) := by ring
      conv_rhs => rw [hk_decomp]
      rw [Nat.add_mul_mod_self_left]

private theorem base_p_decomp {p : ℕ} (hp : 2 ≤ p) :
    ∀ (f a : ℕ), a < p ^ f →
      a = (∑ t ∈ range f, ((a / p ^ t) % p) * p ^ t) ∧
      digitSum p a = ∑ t ∈ range f, ((a / p ^ t) % p)
  | 0, a, ha => by
    have ha0 : a = 0 := by simpa using ha
    subst ha0; simp [digitSum_zero]
  | f + 1, a, ha => by
    have hdiv_lt : a / p < p ^ f := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      simpa only [pow_succ] using ha
    obtain ⟨heq, hds⟩ := base_p_decomp hp f (a / p) hdiv_lt
    rw [Finset.sum_range_succ', Finset.sum_range_succ', pow_zero, Nat.div_one, mul_one]
    have hshift : ∀ t : ℕ, (a / p ^ (t + 1)) % p = ((a / p) / p ^ t) % p := fun t => by
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
    constructor
    · have hmd := (Nat.mod_add_div a p).symm
      calc a = p * (a / p) + a % p := by linarith
        _ = p * (∑ t ∈ range f, (((a / p) / p ^ t) % p) * p ^ t) + a % p := by rw [← heq]
        _ = (∑ t ∈ range f, ((a / p ^ (t + 1)) % p) * p ^ (t + 1)) + a % p := by
            rw [Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [hshift t, pow_succ']
            ring
    · rw [digitSum_eq_mod_add_div hp a, hds, add_comm]
      congr 1
      exact Finset.sum_congr rfl fun t _ => (hshift t).symm

/-- Hou's (P3) identity on a single base-`q` digit `a < p ^ f`. -/
private theorem sum_redExp_mul_pow_eq {p f : ℕ} (hp : 2 ≤ p) (hf : 1 ≤ f)
    {a : ℕ} (ha : a < p ^ f) :
    (p - 1) * (∑ ℓ : Fin f, redExp (p ^ f) (p ^ ℓ.val * a)) =
      (p ^ f - 1) * digitSum p a := by
  have hq2 : 2 ≤ p ^ f := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ p ^ 1 := Nat.pow_le_pow_left hp 1
      _ ≤ p ^ f := Nat.pow_le_pow_right (by omega) hf
  set m := p ^ f - 1
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · simp [digitSum_zero, redExp_zero]
  · by_cases ha_max : a = m
    · subst ha_max
      have hterm : ∀ ℓ : Fin f, redExp (p ^ f) (p ^ ℓ.val * m) = m := fun ℓ => by
        have hpos : 1 ≤ p ^ ℓ.val * m := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
        refine redExp_eq_of_le_of_mod_eq (by omega) le_rfl hpos ?_
        rw [Nat.mul_mod_left, Nat.mod_self]
      simp only [hterm, sum_const, card_fin, smul_eq_mul, m, digitSum_pow_sub_one hp f]
      ring
    · have ha_lt_m : a < m := by omega
      obtain ⟨ha_eq, ha_ds⟩ := base_p_decomp hp f a ha
      let c (t : Fin f) : ℕ := (a / p ^ t.val) % p
      have hc_lt : ∀ t : Fin f, c t < p := fun t => Nat.mod_lt _ (by omega)
      have ha_fin : a = ∑ t : Fin f, c t * p ^ t.val := by
        rw [← Fin.sum_univ_eq_sum_range (fun t => ((a / p ^ t) % p) * p ^ t) f] at ha_eq
        exact ha_eq
      have hds_fin : digitSum p a = ∑ t : Fin f, c t := by
        rw [← Fin.sum_univ_eq_sum_range (fun t => (a / p ^ t) % p) f] at ha_ds
        exact ha_ds
      -- Cyclic shift bijection on `Fin f`
      let rot (ℓ : Fin f) : Fin f ≃ Fin f :=
        { toFun := fun t => ⟨(t.val + ℓ.val) % f, Nat.mod_lt _ (by omega)⟩
          invFun := fun u => ⟨(u.val + (f - ℓ.val)) % f, Nat.mod_lt _ (by omega)⟩
          left_inv := fun t => by
            ext; dsimp
            have h1 : ((t.val + ℓ.val) % f + (f - ℓ.val)) % f = (t.val + f) % f := by
              have hmod : (t.val + ℓ.val) % f ≡ t.val + ℓ.val [MOD f] := Nat.mod_modEq _ f
              have h2 := hmod.add_right (f - ℓ.val)
              rwa [show t.val + ℓ.val + (f - ℓ.val) = t.val + f by omega] at h2
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
          right_inv := fun u => by
            ext; dsimp
            have h1 : ((u.val + (f - ℓ.val)) % f + ℓ.val) % f = (u.val + f) % f := by
              have hmod : (u.val + (f - ℓ.val)) % f ≡ u.val + (f - ℓ.val) [MOD f] :=
                Nat.mod_modEq _ f
              have h2 := hmod.add_right ℓ.val
              rwa [show u.val + (f - ℓ.val) + ℓ.val = u.val + f by omega] at h2
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt] }
      let r (ℓ : Fin f) : ℕ := ∑ t : Fin f, c t * p ^ (rot ℓ t).val
      have hex_pos : ∃ t₀ : Fin f, 1 ≤ c t₀ := by
        by_contra hall
        push Not at hall
        have hz : ∀ t : Fin f, c t = 0 := fun t => by have := hall t; omega
        have : a = 0 := by simp [ha_fin, hz]
        omega
      have hex_lt : ∃ t₁ : Fin f, c t₁ < p - 1 := by
        by_contra hall
        push Not at hall
        have heq_p1 : ∀ t : Fin f, c t = p - 1 := fun t => by
          have := hc_lt t; have := hall t; omega
        have ha_m : a = m := by
          rw [ha_fin]
          simp only [heq_p1, ← Finset.mul_sum]
          rw [Fin.sum_univ_eq_sum_range (fun u => p ^ u) f, mul_comm,
            geom_sum_mul_of_one_le (by omega) f]
        exact ha_max ha_m
      have hr_pos : ∀ ℓ : Fin f, 1 ≤ r ℓ := fun ℓ => by
        obtain ⟨t₀, ht₀⟩ := hex_pos
        have hmem : t₀ ∈ (univ : Finset (Fin f)) := mem_univ t₀
        have hterm : 1 ≤ c t₀ * p ^ (rot ℓ t₀).val :=
          Nat.mul_pos ht₀ (Nat.pow_pos (by omega))
        exact hterm.trans
          (Finset.single_le_sum (f := fun t => c t * p ^ (rot ℓ t).val)
            (fun _ _ => Nat.zero_le _) hmem)
      have hr_lt_m : ∀ ℓ : Fin f, r ℓ < m := fun ℓ => by
        obtain ⟨t₁, ht₁⟩ := hex_lt
        have hlt_sum : (∑ t : Fin f, c t * p ^ (rot ℓ t).val) <
            ∑ t : Fin f, (p - 1) * p ^ (rot ℓ t).val := by
          refine Finset.sum_lt_sum (fun t _ => Nat.mul_le_mul_right _ (by have := hc_lt t; omega))
            ⟨t₁, mem_univ t₁, Nat.mul_lt_mul_of_pos_right ht₁ (Nat.pow_pos (by omega))⟩
        have hrot_sum : (∑ t : Fin f, (p - 1) * p ^ (rot ℓ t).val) = m := by
          rw [(rot ℓ).sum_comp (fun u : Fin f => (p - 1) * p ^ u.val), ← Finset.mul_sum,
            Fin.sum_univ_eq_sum_range (fun u => p ^ u) f, mul_comm,
            geom_sum_mul_of_one_le (by omega) f]
        exact hlt_sum.trans_eq hrot_sum
      have hr_mod : ∀ ℓ : Fin f, (p ^ ℓ.val * a) % m = r ℓ % m := fun ℓ => by
        rw [ha_fin, Finset.mul_sum]
        have hterm_mod : ∀ t : Fin f,
            (p ^ ℓ.val * (c t * p ^ t.val)) % m = (c t * p ^ (rot ℓ t).val) % m := fun t => by
          by_cases hsum_lt : t.val + ℓ.val < f
          · have hrot_eq : (rot ℓ t).val = t.val + ℓ.val := Nat.mod_eq_of_lt hsum_lt
            rw [hrot_eq, pow_add, show p ^ ℓ.val * (c t * p ^ t.val) =
              c t * (p ^ t.val * p ^ ℓ.val) by ring]
          · have hlt2 : t.val + ℓ.val < f + f := by omega
            have hrot_eq : (rot ℓ t).val = t.val + ℓ.val - f := by
              dsimp [rot]
              have h1 : t.val + ℓ.val = (t.val + ℓ.val - f) + f * 1 := by omega
              conv_lhs => rw [h1]
              rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
            have hexp : p ^ ℓ.val * (c t * p ^ t.val) =
                c t * p ^ (t.val + ℓ.val - f) + m * (c t * p ^ (t.val + ℓ.val - f)) := by
              have hp_eq : p ^ f = m + 1 := by omega
              calc p ^ ℓ.val * (c t * p ^ t.val)
                  = c t * p ^ (t.val + ℓ.val) := by rw [pow_add]; ring
                _ = c t * (p ^ f * p ^ (t.val + ℓ.val - f)) := by
                    rw [← pow_add, show f + (t.val + ℓ.val - f) = t.val + ℓ.val by omega]
                _ = c t * ((m + 1) * p ^ (t.val + ℓ.val - f)) := by rw [hp_eq]
                _ = c t * p ^ (t.val + ℓ.val - f) + m * (c t * p ^ (t.val + ℓ.val - f)) := by ring
            rw [hexp, hrot_eq, Nat.add_mul_mod_self_left]
        have hcong : ∀ s : Finset (Fin f),
            (∑ t ∈ s, p ^ ℓ.val * (c t * p ^ t.val)) % m =
              (∑ t ∈ s, c t * p ^ (rot ℓ t).val) % m := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert t s ht ih =>
            rw [sum_insert ht, sum_insert ht, Nat.add_mod, hterm_mod t, ih, ← Nat.add_mod]
        exact hcong univ
      have hredExp_eq : ∀ ℓ : Fin f, redExp (p ^ f) (p ^ ℓ.val * a) = r ℓ := fun ℓ =>
        redExp_eq_of_le_of_mod_eq (hr_pos ℓ) (hr_lt_m ℓ).le
          (Nat.mul_pos (Nat.pow_pos (by omega)) ha_pos) (hr_mod ℓ)
      simp only [hredExp_eq]
      have hswap : (∑ ℓ : Fin f, r ℓ) =
          (∑ t : Fin f, c t) * (∑ u : Fin f, p ^ u.val) := by
        dsimp only [r]
        rw [Finset.sum_comm]
        have hinner : ∀ t : Fin f,
            (∑ ℓ : Fin f, c t * p ^ (rot ℓ t).val) = c t * (∑ u : Fin f, p ^ u.val) := fun t => by
          rw [← Finset.mul_sum]
          congr 1
          let rot' : Fin f ≃ Fin f :=
            { toFun := fun ℓ => rot ℓ t
              invFun := fun u => ⟨(u.val + (f - t.val)) % f, Nat.mod_lt _ (by omega)⟩
              left_inv := fun ℓ => by
                ext; dsimp [rot]
                have h1 : ((t.val + ℓ.val) % f + (f - t.val)) % f = (ℓ.val + f) % f := by
                  have hmod : (t.val + ℓ.val) % f ≡ t.val + ℓ.val [MOD f] := Nat.mod_modEq _ f
                  have h2 := hmod.add_right (f - t.val)
                  rwa [show t.val + ℓ.val + (f - t.val) = ℓ.val + f by omega] at h2
                rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ℓ.isLt]
              right_inv := fun u => by
                ext; dsimp [rot]
                have h1 : (t.val + (u.val + (f - t.val)) % f) % f = (u.val + f) % f := by
                  have hmod : (u.val + (f - t.val)) % f ≡ u.val + (f - t.val) [MOD f] :=
                    Nat.mod_modEq _ f
                  have h2 := hmod.add_left t.val
                  rwa [show t.val + (u.val + (f - t.val)) = u.val + f by omega] at h2
                rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt] }
          exact rot'.sum_comp (fun u : Fin f => p ^ u.val)
        simp_rw [hinner, ← Finset.sum_mul]
      rw [hswap, ← mul_assoc, mul_comm (p - 1), mul_assoc,
        Fin.sum_univ_eq_sum_range (fun u => p ^ u) f, mul_comm (p - 1),
        geom_sum_mul_of_one_le (by omega) f, mul_comm, hds_fin]

/-- Hou's (P3) identity for arbitrary `k : ℕ`. -/
private theorem sum_houWeight_eq {p f : ℕ} (hp : 2 ≤ p) (hf : 1 ≤ f) :
    ∀ k : ℕ, (p - 1) * (∑ ℓ : Fin f, houWeight p f ℓ k) = (p ^ f - 1) * digitSum p k := by
  have hq : 1 < p ^ f := by
    calc 1 < p ^ 1 := by rw [pow_one]; omega
      _ ≤ p ^ f := Nat.pow_le_pow_right (by omega) hf
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [houWeight_zero, digitSum_zero]
    · simp_rw [houWeight_eq_mod_add_div hp hf _ k]
      rw [Finset.sum_add_distrib, mul_add,
        sum_redExp_mul_pow_eq hp hf (Nat.mod_lt k (by omega)),
        ih (k / p ^ f) (Nat.div_lt_self hk hq), ← mul_add]
      congr 1
      have hmd := (Nat.mod_add_div k (p ^ f)).symm
      conv_rhs => rw [hmd]
      exact (digitSum_add_mul_pow hp f (k / p ^ f) (k % p ^ f) (Nat.mod_lt k (by omega))).symm

/-! #### Elementary unramified Teichmüller lift ring `AdjoinRoot h` -/

/-- Ring-isomorphism invariance of common-zero counts, `totalDegree`, and `pWeightDegree`. -/
private theorem common_zeros_congr_ringEquiv {F K : Type*} [Field F] [Finite F]
    [Field K] [Finite K] (e : F ≃+* K) {n r : ℕ} (P : Fin r → MvPolynomial (Fin n) F) :
    Set.ncard {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} =
      Set.ncard {y : Fin n → K | ∀ i : Fin r, eval y ((P i).map e.toRingHom) = 0} := by
  classical
  let : Fintype F := Fintype.ofFinite F
  let : Fintype K := Fintype.ofFinite K
  let sF : Finset (Fin n → F) := univ.filter fun x => ∀ i : Fin r, eval x (P i) = 0
  let sK : Finset (Fin n → K) :=
    univ.filter fun y => ∀ i : Fin r, eval y ((P i).map e.toRingHom) = 0
  have hF : ({x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} : Set (Fin n → F)) = ↑sF := by
    ext x; simp [sF]
  have hK : ({y : Fin n → K | ∀ i : Fin r, eval y ((P i).map e.toRingHom) = 0} : Set (Fin n → K)) =
      ↑sK := by
    ext y; simp [sK]
  rw [hF, hK, Set.ncard_coe_finset, Set.ncard_coe_finset]
  refine Finset.card_bij (fun x _ => e ∘ x) ?_ ?_ ?_
  · intro x hx
    have hx' := (mem_filter.mp hx).right
    refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
    have hev := MvPolynomial.map_eval e.toRingHom x (P i)
    change eval (⇑e.toRingHom ∘ x) ((P i).map e.toRingHom) = 0
    rw [← hev, hx' i, map_zero]
  · intro x₁ _ x₂ _ h
    funext v
    exact e.injective (congrFun h v)
  · intro y hy
    have hy' := (mem_filter.mp hy).right
    refine ⟨fun v => e.symm (y v), mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩,
      funext fun v => e.apply_symm_apply (y v)⟩
    have hev := MvPolynomial.map_eval e.toRingHom (fun v => e.symm (y v)) (P i)
    have hcomp : e.toRingHom ∘ (fun v => e.symm (y v)) = y :=
      funext fun v => e.apply_symm_apply (y v)
    rw [hcomp, hy' i] at hev
    exact e.injective (hev.trans (map_zero e).symm)

private theorem totalDegree_map_ringEquiv {F K : Type*} [CommSemiring F] [CommSemiring K]
    (e : F ≃+* K) {σ : Type*} (P : MvPolynomial σ F) :
    (P.map e.toRingHom).totalDegree = P.totalDegree := by
  classical
  have hinj : Function.Injective ⇑e.toRingHom := e.injective
  simp only [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective P hinj]

private theorem pWeightDegree_map_ringEquiv {F K : Type*} [CommSemiring F]
    [CommSemiring K] (e : F ≃+* K) (p : ℕ) {σ : Type*} (P : MvPolynomial σ F) :
    pWeightDegree p (P.map e.toRingHom) = pWeightDegree p P := by
  classical
  have hinj : Function.Injective ⇑e.toRingHom := e.injective
  simp only [pWeightDegree, MvPolynomial.support_map_of_injective P hinj]

/-- Construct an unramified Teichmüller lift ring `R` (`Type 0`) for any `Type 0` finite field `K`
of characteristic `p`, equipped with a surjective reduction `π : R →+* K` with kernel `(p)` and
exact `p ^ k` reflection on `ℕ`. -/
private theorem exists_unramified_lift_ring (K : Type) [Field K] [Finite K]
    {p : ℕ} [Fact p.Prime] [CharP K p] :
    ∃ (R : Type) (_ : CommRing R) (π : R →+* K),
      Function.Surjective π ∧
      (∀ x : R, π x = 0 ↔ (p : R) ∣ x) ∧
      (∀ m k : ℕ, ((p : R) ^ k ∣ (m : R)) ↔ p ^ k ∣ m) := by
  classical
  let : Fintype K := Fintype.ofFinite K
  let : Algebra (ZMod p) K := ZMod.algebra K p
  obtain ⟨g, hg_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  let α : K := (g : K)
  have hα_int : IsIntegral (ZMod p) α := Algebra.IsIntegral.isIntegral α
  obtain ⟨hbar, hbar_monic, hd_pos, hbar_aeval, hbar_dvd⟩ :
      ∃ hbar : Polynomial (ZMod p), hbar.Monic ∧ 0 < hbar.natDegree ∧
        Polynomial.aeval α hbar = 0 ∧ ∀ q, Polynomial.aeval α q = 0 → hbar ∣ q :=
    ⟨minpoly (ZMod p) α, minpoly.monic hα_int, minpoly.natDegree_pos hα_int,
      minpoly.aeval (ZMod p) α, fun _ => minpoly.dvd (ZMod p) α⟩
  set d := hbar.natDegree
  let h : Polynomial ℤ :=
    Polynomial.X ^ d + ∑ i ∈ range d, Polynomial.C ((hbar.coeff i).val : ℤ) * Polynomial.X ^ i
  have hlow_deg : (∑ i ∈ range d,
      Polynomial.C ((hbar.coeff i).val : ℤ) * Polynomial.X ^ i).natDegree < d := by
    have hrec : ∀ m ≤ d, (∑ i ∈ range m,
        Polynomial.C ((hbar.coeff i).val : ℤ) * Polynomial.X ^ i).natDegree < d := by
      intro m hm
      induction m with
      | zero => simpa using hd_pos
      | succ m ih =>
        rw [Finset.sum_range_succ]
        refine (Polynomial.natDegree_add_le _ _).trans_lt (Nat.max_lt.mpr ⟨ih (by omega), ?_⟩)
        exact (Polynomial.natDegree_C_mul_X_pow_le _ m).trans_lt (by omega)
    exact hrec d le_rfl
  have hh_deg : h.natDegree = d := by
    dsimp only [h]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow d
    · rwa [Polynomial.natDegree_X_pow]
  have hh_monic : h.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hh_deg]
    dsimp only [h]
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_self,
      Polynomial.coeff_eq_zero_of_natDegree_lt hlow_deg, add_zero]
  have hcast_eq : Int.castRingHom K = (algebraMap (ZMod p) K).comp (Int.castRingHom (ZMod p)) := by
    ext n; simp
  have hmap_hbar : Polynomial.map (Int.castRingHom (ZMod p)) h = hbar := by
    ext k
    simp only [h, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C]
    have hcoeff_sum : ((∑ i ∈ range d,
        Polynomial.C ((Int.castRingHom (ZMod p)) ((hbar.coeff i).val : ℤ)) *
          Polynomial.X ^ i : Polynomial (ZMod p))).coeff k =
        if k < d then hbar.coeff k else 0 := by
      have hl := map_sum (Polynomial.lcoeff (ZMod p) k)
        (fun i => Polynomial.C ((Int.castRingHom (ZMod p)) ((hbar.coeff i).val : ℤ)) *
          Polynomial.X ^ i) (range d)
      change ((∑ i ∈ range d, _ : Polynomial (ZMod p))).coeff k = _ at hl
      rw [hl]
      have hterm : ∀ i : ℕ,
          (Polynomial.lcoeff (ZMod p) k)
            (Polynomial.C ((Int.castRingHom (ZMod p)) ((hbar.coeff i).val : ℤ)) *
              Polynomial.X ^ i) =
          if k = i then hbar.coeff i else 0 := fun i => by
        change (Polynomial.C _ * Polynomial.X ^ i).coeff k = _
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hcast_i : (Int.castRingHom (ZMod p)) ((hbar.coeff i).val : ℤ) = hbar.coeff i := by
          simp
        rw [hcast_i]
        simp only [mul_ite, mul_one, mul_zero]
      simp_rw [hterm]
      by_cases hk : k < d
      · rw [ite_eq_left hk, Finset.sum_eq_single k]
        · simp
        · intro b _ hbk; exact ite_eq_right (Ne.symm hbk)
        · intro hnot; exact absurd (mem_range.mpr hk) hnot
      · rw [ite_eq_right hk]
        refine Finset.sum_eq_zero fun b hb => ite_eq_right ?_
        have := mem_range.mp hb; omega
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, hcoeff_sum]
    by_cases hk_lt : k < d
    · rw [ite_eq_right (by omega : ¬(k = d)), ite_eq_left hk_lt, zero_add]
    · rw [ite_eq_right hk_lt, add_zero]
      by_cases hk_eq : k = d
      · rw [ite_eq_left hk_eq, hk_eq]
        exact hbar_monic.coeff_natDegree.symm
      · rw [ite_eq_right hk_eq, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have heval_zero : Polynomial.eval₂ (Int.castRingHom K) α h = 0 := by
    rw [hcast_eq, ← Polynomial.eval₂_map, hmap_hbar]
    exact hbar_aeval
  let R := AdjoinRoot h
  let π : R →+* K := AdjoinRoot.lift (Int.castRingHom K) α heval_zero
  have hπ_surj : Function.Surjective π := by
    intro a
    by_cases ha0 : a = 0
    · subst ha0; exact ⟨0, map_zero π⟩
    · let u : Kˣ := Units.mk0 a ha0
      have hcard_u : Nat.card Kˣ = Fintype.card Kˣ := Nat.card_eq_fintype_card
      rw [hcard_u] at hg_ord
      let powMap : Fin (Fintype.card Kˣ) → Kˣ := fun j => g ^ j.val
      have hinj : Function.Injective powMap := by
        intro j₁ j₂ hj
        ext
        have h1 : j₁.val ∈ Set.Iio (orderOf g) := by rw [Set.mem_Iio, hg_ord]; exact j₁.isLt
        have h2 : j₂.val ∈ Set.Iio (orderOf g) := by rw [Set.mem_Iio, hg_ord]; exact j₂.isLt
        exact pow_injOn_Iio_orderOf h1 h2 hj
      obtain ⟨j, hj⟩ :=
        ((Fintype.bijective_iff_injective_and_card powMap).mpr ⟨hinj, Fintype.card_fin _⟩).right u
      refine ⟨AdjoinRoot.root h ^ j.val, ?_⟩
      rw [map_pow, AdjoinRoot.lift_root]
      have hval := congrArg Units.val hj
      simpa only [powMap, u, α, Units.val_pow_eq_pow_val, Units.val_mk0] using hval
  obtain ⟨B, hB_dim, hB_gen⟩ :
      ∃ B : PowerBasis ℤ R, B.dim = d ∧ B.gen = AdjoinRoot.root h :=
    ⟨AdjoinRoot.powerBasis' hh_monic,
      (AdjoinRoot.powerBasis'_dim hh_monic).trans hh_deg,
      AdjoinRoot.powerBasis'_gen hh_monic⟩
  have hα_li : ∀ c : Fin B.dim → ZMod p,
      (∑ i : Fin B.dim, (algebraMap (ZMod p) K (c i)) * α ^ i.val) = 0 → ∀ i, c i = 0 := by
    intro c hc
    by_contra hnot
    push Not at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    let qPoly : Polynomial (ZMod p) := ∑ i : Fin B.dim, Polynomial.C (c i) * Polynomial.X ^ i.val
    have hq_aeval : Polynomial.aeval α qPoly = 0 := by
      simpa only [qPoly, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow] using hc
    have hdvd : hbar ∣ qPoly := hbar_dvd qPoly hq_aeval
    have hq_deg : qPoly.natDegree < d := by
      have hrec : ∀ s : Finset (Fin B.dim),
          (∑ i ∈ s, Polynomial.C (c i) * Polynomial.X ^ i.val).natDegree < d := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using hd_pos
        | @insert i s hi ih =>
          rw [sum_insert hi]
          refine (Polynomial.natDegree_add_le _ _).trans_lt (Nat.max_lt.mpr ⟨?_, ih⟩)
          exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt (hB_dim ▸ i.isLt)
      exact hrec univ
    have hq_zero : qPoly = 0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd hq_deg
    have hcoeff_i₀ : qPoly.coeff i₀.val = c i₀ := by
      have hl := map_sum (Polynomial.lcoeff (ZMod p) i₀.val)
        (fun i : Fin B.dim => Polynomial.C (c i) * Polynomial.X ^ i.val) univ
      change qPoly.coeff i₀.val = _ at hl
      rw [hl, Finset.sum_eq_single i₀]
      · change (Polynomial.C (c i₀) * Polynomial.X ^ i₀.val).coeff i₀.val = c i₀
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
      · intro b _ hb
        change (Polynomial.C (c b) * Polynomial.X ^ b.val).coeff i₀.val = 0
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right (Fin.val_ne_of_ne hb.symm), mul_zero]
      · intro habs; exact absurd (mem_univ i₀) habs
    rw [hq_zero, Polynomial.coeff_zero] at hcoeff_i₀
    exact hi₀ hcoeff_i₀.symm
  have hker : ∀ x : R, π x = 0 ↔ (p : R) ∣ x := by
    intro x
    have hx_sum : x = ∑ i : Fin B.dim, (B.basis.repr x i : R) * B.gen ^ i.val := by
      conv_lhs => rw [← B.basis.sum_repr x]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [PowerBasis.basis_eq_pow, zsmul_eq_mul]
    constructor
    · intro hπ0
      rw [hx_sum, map_sum] at hπ0
      have hπ_sum : (∑ i : Fin B.dim,
          algebraMap (ZMod p) K ((B.basis.repr x i : ℤ) : ZMod p) * α ^ i.val) = 0 := by
        refine Eq.trans ?_ hπ0
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, map_pow, hB_gen, AdjoinRoot.lift_root]
        congr 1
        simp
      have hall0 := hα_li _ hπ_sum
      have hdvd_i : ∀ i : Fin B.dim, (p : ℤ) ∣ B.basis.repr x i := fun i =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (hall0 i)
      choose q_i hq_i using hdvd_i
      refine ⟨∑ i : Fin B.dim, (q_i i : R) * B.gen ^ i.val, ?_⟩
      rw [hx_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hq_i i, Int.cast_mul, Int.cast_natCast, mul_assoc]
    · rintro ⟨y, rfl⟩
      rw [map_mul, map_natCast, CharP.cast_eq_zero K p, zero_mul]
  have hreflect : ∀ m k : ℕ, ((p : R) ^ k ∣ (m : R)) ↔ p ^ k ∣ m := by
    intro m k
    constructor
    · rintro ⟨y, hy⟩
      let i0 : Fin B.dim := ⟨0, hB_dim ▸ hd_pos⟩
      have h1_eq : (1 : R) = B.basis i0 := by
        rw [PowerBasis.basis_eq_pow, pow_zero]
      have hm_repr : B.basis.repr (m : R) i0 = (m : ℤ) := by
        have hm_smul : (m : R) = (m : ℤ) • B.basis i0 := by
          rw [← h1_eq, zsmul_eq_mul, Int.cast_natCast, mul_one]
        rw [hm_smul, map_smul, Finsupp.smul_apply, B.basis.repr_self, smul_eq_mul,
          Finsupp.single_apply, ite_eq_left rfl, mul_one]
      have hrhs_repr : B.basis.repr ((p : R) ^ k * y) i0 = (p : ℤ) ^ k * B.basis.repr y i0 := by
        have hsmul : (p : R) ^ k * y = ((p : ℤ) ^ k) • y := by
          rw [zsmul_eq_mul, Int.cast_pow, Int.cast_natCast]
        rw [hsmul, map_smul, Finsupp.smul_apply, smul_eq_mul]
      rw [hy, hrhs_repr] at hm_repr
      have hdvd_z : ((p ^ k : ℕ) : ℤ) ∣ (m : ℤ) :=
        ⟨B.basis.repr y i0, by push_cast; exact hm_repr.symm⟩
      exact Int.ofNat_dvd.mp hdvd_z
    · rintro ⟨c, rfl⟩
      exact ⟨(c : R), by push_cast; rfl⟩
  exact ⟨R, inferInstance, π, hπ_surj, hker, hreflect⟩

/-- Binomial lifting congruence: if `(p : R) ^ t ∣ (x - y)` (`1 ≤ t`), then
`(p : R) ^ (t + 1) ∣ (x ^ p - y ^ p)`. -/
private theorem pow_p_sub_dvd_of_sub_dvd {R : Type*} [CommRing R] {p t : ℕ}
    (hp : p.Prime) (ht : 1 ≤ t) {x y : R} (hdvd : (p : R) ^ t ∣ x - y) :
    (p : R) ^ (t + 1) ∣ x ^ p - y ^ p := by
  obtain ⟨z, hz⟩ := hdvd
  have hx : x = (p : R) ^ t * z + y := eq_add_of_sub_eq hz
  rw [hx, add_pow, Finset.sum_range_succ']
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one,
    add_sub_cancel_right]
  refine Finset.dvd_sum fun j hj => ?_
  have hj_lt : j < p := mem_range.mp hj
  by_cases hj_last : j + 1 = p
  · rw [hj_last, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one,
      mul_pow, ← pow_mul]
    refine dvd_mul_of_dvd_left (pow_dvd_pow (p : R) ?_) _
    have hp2 := hp.two_le
    nlinarith
  · have hch_dvd : p ∣ p.choose (j + 1) :=
      hp.dvd_choose_self (Nat.succ_ne_zero j) (by omega)
    obtain ⟨c, hc⟩ := hch_dvd
    rw [hc, Nat.cast_mul, mul_pow, ← pow_mul]
    have hexp : t + 1 ≤ t * (j + 1) + 1 := by nlinarith
    calc (p : R) ^ (t + 1)
        ∣ (p : R) ^ (t * (j + 1) + 1) := pow_dvd_pow (p : R) hexp
      _ ∣ (p : R) ^ (t * (j + 1)) * z ^ (j + 1) * y ^ (p - (j + 1)) * ((p : R) * (c : R)) :=
          ⟨z ^ (j + 1) * y ^ (p - (j + 1)) * (c : R), by rw [pow_succ]; ring⟩

private theorem pow_p_pow_sub_dvd {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    {x y : R} (hdvd : (p : R) ∣ x - y) :
    ∀ k : ℕ, (p : R) ^ (k + 1) ∣ x ^ (p ^ k) - y ^ (p ^ k)
  | 0 => by simpa using hdvd
  | k + 1 => by
    have ih := pow_p_pow_sub_dvd hp hdvd k
    have hstep := pow_p_sub_dvd_of_sub_dvd hp (Nat.succ_pos k) ih
    rwa [← pow_mul, ← pow_mul, ← pow_succ] at hstep

private theorem prod_sub_one_dvd {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (d : R) (a : ι → R) (ha : ∀ i ∈ s, d ∣ a i - 1) :
    d ∣ (∏ i ∈ s, a i) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi]
    have h1 : d ∣ a i - 1 := ha i (mem_insert_self i s)
    have h2 : d ∣ (∏ j ∈ s, a j) - 1 := ih (fun j hj => ha j (mem_insert_of_mem hj))
    have hid : a i * (∏ j ∈ s, a j) - 1 =
        (a i - 1) * (∏ j ∈ s, a j) + ((∏ j ∈ s, a j) - 1) := by ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) h2

private theorem card_zero_add_card_pos_eq_n {n : ℕ} (g : Fin n → ℕ) :
    (univ.filter fun v : Fin n => g v = 0).card +
      (univ.filter fun v : Fin n => 0 < g v).card = n := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun v : Fin n => g v = 0)
  rw [Finset.card_univ, Fintype.card_fin] at h
  have hpos_eq : (univ.filter fun v : Fin n => ¬ (g v = 0)) =
      univ.filter fun v : Fin n => 0 < g v := by
    ext v; simp only [mem_filter, mem_univ, true_and]; omega
  rwa [hpos_eq] at h

private theorem charP_of_card_eq_prime_pow (F : Type u) [Field F] [Fintype F]
    {p f : ℕ} [Fact p.Prime] (hcard : Fintype.card F = p ^ f) : CharP F p := by
  have hp : p.Prime := Fact.out
  obtain ⟨p_ch, hp_ch_inst⟩ := CharP.exists F
  obtain ⟨_, hp_ch, hcard_ch⟩ := FiniteField.card F p_ch
  have hp_eq : p = p_ch := by
    have hdvd : p_ch ∣ p ^ f := by
      rw [← hcard, hcard_ch]
      exact dvd_pow_self p_ch (PNat.ne_zero _)
    exact ((Nat.prime_dvd_prime_iff_eq hp_ch hp).mp (hp_ch.dvd_of_dvd_pow hdvd)).symm
  exact hp_eq ▸ hp_ch_inst

/-- Master unified Teichmüller-expansion theorem in `Type 0`: simultaneously proves both
Katz's `p ^ (f * μ)` divisibility and Moreno–Moreno's `p ^ μ_MM` divisibility for any `Type 0`
finite field `K` with `Fintype.card K = p ^ f`. -/
private theorem unified_katz_and_morenoMoreno_type0 (K : Type) [Field K] [Fintype K]
    {p f n r : ℕ} [Fact p.Prime] (hcard : Fintype.card K = p ^ f)
    (P : Fin r → MvPolynomial (Fin n) K) :
    (∀ {D : ℕ}, 1 ≤ D → ∀ d : Fin r → ℕ,
      (∀ i, (P i).totalDegree ≤ d i) → (∀ i, d i ≤ D) →
        p ^ (f * ((n - ∑ i : Fin r, d i + D - 1) / D)) ∣
          Set.ncard {x : Fin n → K | ∀ i : Fin r, eval x (P i) = 0}) ∧
    (∀ {W : ℕ}, 1 ≤ W → ∀ w : Fin r → ℕ,
      (∀ i, pWeightDegree p (P i) ≤ w i) → (∀ i, w i ≤ W) →
        p ^ ((f * (n - ∑ i : Fin r, w i) + W - 1) / W) ∣
          Set.ncard {x : Fin n → K | ∀ i : Fin r, eval x (P i) = 0}) := by
  classical
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hcard_ge2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hf1 : 1 ≤ f := by
    by_contra hf0
    have : f = 0 := by omega
    subst this; rw [pow_zero] at hcard; omega
  have : CharP K p := charP_of_card_eq_prime_pow K hcard
  set q := p ^ f
  have hq2 : 2 ≤ q := hcard ▸ hcard_ge2
  -- Suffices to prove `p ^ target ∣ #Z` when `target ≤ f * n` and active tuple bounds hold.
  suffices hmaster : ∀ target : ℕ, target ≤ f * n →
      (∀ (I : Finset (Fin r)), I.Nonempty → (∀ i ∈ I, P i ≠ 0) →
        ∀ (M : ℕ), target < M →
        ∀ (k : (i : Fin r) → ((Fin n →₀ ℕ) → ℕ)),
          (∀ i ∈ I, ∑ m ∈ (P i).support, k i m = q ^ (M - 1) * (q - 1)) →
          (∀ v : Fin n,
            let u := ∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v
            u = 0 ∨ (q - 1) ∣ u) →
          ∀ V_mult : ℕ,
            (p - 1) * V_mult + I.card * (f * (p - 1)) =
              (∑ i ∈ I, ∑ m ∈ (P i).support, digitSum p (k i m)) →
          target ≤ f * (univ.filter fun v : Fin n =>
            (∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v) = 0).card + V_mult) →
      p ^ target ∣ Set.ncard {x : Fin n → K | ∀ i : Fin r, eval x (P i) = 0} by
    refine ⟨?_, ?_⟩
    · intro D hD d hdeg hdD
      set μ := (n - ∑ i : Fin r, d i + D - 1) / D
      have hμ_le_n : μ ≤ n := by
        dsimp only [μ]
        refine (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < D)).mpr ?_
        have hDn : n ≤ D * n := Nat.le_mul_of_pos_left n hD
        omega
      refine hmaster (f * μ) (Nat.mul_le_mul_left f hμ_le_n) ?_
      intro I hI_ne hI_nz M _ k hk_sum hu_dvd V_mult hV_mult
      set n₀ := (univ.filter fun v : Fin n =>
        (∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v) = 0).card
      set n₁ := (univ.filter fun v : Fin n =>
        0 < ∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v).card
      have hn_part : n₀ + n₁ = n :=
        card_zero_add_card_pos_eq_n fun v => ∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v
      set N := q ^ (M - 1) * (q - 1)
      have hN_pos : 1 ≤ N := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have hS_div : ∀ i ∈ I, ∀ ℓ : Fin f,
          (q - 1) ∣ ∑ m ∈ (P i).support, houWeight p f ℓ (k i m) := by
        intro i hi ℓ
        rw [Nat.dvd_iff_mod_eq_zero]
        have hcong : ∀ s : Finset (Fin n →₀ ℕ),
            (∑ m ∈ s, houWeight p f ℓ (k i m)) % (q - 1) =
              (∑ m ∈ s, p ^ ℓ.val * k i m) % (q - 1) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert m s hm ih =>
            rw [sum_insert hm, sum_insert hm, Nat.add_mod,
              houWeight_mod_eq hp2 hf1 ℓ (k i m), ih, ← Nat.add_mod]
        rw [hcong, ← Finset.mul_sum, hk_sum i hi]
        have hmul_q1 : p ^ ℓ.val * N = (q - 1) * (p ^ ℓ.val * q ^ (M - 1)) := by
          dsimp only [N]; ring
        rw [hmul_q1, Nat.mul_mod_right]
      have hS_pos : ∀ i ∈ I, ∀ ℓ : Fin f,
          1 ≤ ∑ m ∈ (P i).support, houWeight p f ℓ (k i m) := by
        intro i hi ℓ
        by_contra h0
        have hall0 : ∀ m ∈ (P i).support, houWeight p f ℓ (k i m) = 0 := fun m hm => by
          have hle := Finset.single_le_sum (f := fun m => houWeight p f ℓ (k i m))
            (fun _ _ => Nat.zero_le _) hm
          omega
        have hk0 : ∀ m ∈ (P i).support, k i m = 0 := fun m hm =>
          (houWeight_eq_zero_iff hp2 hf1 ℓ _).mp (hall0 m hm)
        have hsum0 : ∑ m ∈ (P i).support, k i m = 0 := Finset.sum_eq_zero hk0
        rw [hk_sum i hi] at hsum0
        omega
      have hper_ℓ : ∀ ℓ : Fin f,
          ((n₁ - ∑ i ∈ I, d i + D - 1) / D + I.card) * (q - 1) ≤
            ∑ i ∈ I, ∑ m ∈ (P i).support, houWeight p f ℓ (k i m) := by
        intro ℓ
        let S_i (i : Fin r) : ℕ := ∑ m ∈ (P i).support, houWeight p f ℓ (k i m)
        let K_i (i : Fin r) : ℕ := S_i i / (q - 1)
        have hSK : ∀ i ∈ I, S_i i = K_i i * (q - 1) := fun i hi =>
          (Nat.div_mul_cancel (hS_div i hi ℓ)).symm
        have hK_pos : ∀ i ∈ I, 1 ≤ K_i i := fun i hi => by
          have hs : 1 ≤ S_i i := hS_pos i hi ℓ
          rw [hSK i hi] at hs
          rcases Nat.eq_zero_or_pos (K_i i) with h0 | hp_k
          · rw [h0, zero_mul] at hs; omega
          · exact hp_k
        let V₁ := univ.filter fun v : Fin n =>
          0 < ∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v
        have hv_ge : ∀ v ∈ V₁,
            q - 1 ≤ ∑ i ∈ I, ∑ m ∈ (P i).support, houWeight p f ℓ (k i m) * m v := by
          intro v hv
          have hu_pos : 0 < ∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v :=
            (mem_filter.mp hv).right
          have hw_pos : 0 < ∑ i ∈ I, ∑ m ∈ (P i).support, houWeight p f ℓ (k i m) * m v := by
            by_contra hw0
            have hall_i : ∀ i ∈ I, ∀ m ∈ (P i).support, houWeight p f ℓ (k i m) * m v = 0 := by
              intro i hi m hm
              have h1 := Finset.single_le_sum (f := fun m' => houWeight p f ℓ (k i m') * m' v)
                (fun _ _ => Nat.zero_le _) hm
              have h2 := Finset.single_le_sum
                (f := fun j => ∑ m' ∈ (P j).support, houWeight p f ℓ (k j m') * m' v)
                (fun _ _ => Nat.zero_le _) hi
              omega
            have hall_k : ∀ i ∈ I, ∀ m ∈ (P i).support, k i m * m v = 0 := by
              intro i hi m hm
              rcases mul_eq_zero.mp (hall_i i hi m hm) with hw_z | hmv_z
              · rw [(houWeight_eq_zero_iff hp2 hf1 ℓ _).mp hw_z, zero_mul]
              · rw [hmv_z, mul_zero]
            have hsum0 : (∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v) = 0 :=
              Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero (hall_k i hi)
            omega
          have hw_dvd : (q - 1) ∣
              ∑ i ∈ I, ∑ m ∈ (P i).support, houWeight p f ℓ (k i m) * m v := by
            have hu_d : (q - 1) ∣ ∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v :=
              (hu_dvd v).resolve_left (by omega)
            rw [Nat.dvd_iff_mod_eq_zero] at hu_d ⊢
            have hmod_eq :
                (∑ i ∈ I, ∑ m ∈ (P i).support, houWeight p f ℓ (k i m) * m v) % (q - 1) =
                (p ^ ℓ.val * ∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v) % (q - 1) := by
              rw [Finset.mul_sum]
              have houter : ∀ sI : Finset (Fin r),
                  (∑ i ∈ sI, ∑ m ∈ (P i).support, houWeight p f ℓ (k i m) * m v) % (q - 1) =
                  (∑ i ∈ sI, p ^ ℓ.val * ∑ m ∈ (P i).support, k i m * m v) % (q - 1) := by
                intro sI
                induction sI using Finset.induction_on with
                | empty => simp
                | @insert i sI hi ih =>
                  rw [sum_insert hi, sum_insert hi, Nat.add_mod, ih]
                  have hinner : ∀ sm : Finset (Fin n →₀ ℕ),
                      (∑ m ∈ sm, houWeight p f ℓ (k i m) * m v) % (q - 1) =
                      (p ^ ℓ.val * ∑ m ∈ sm, k i m * m v) % (q - 1) := by
                    intro sm
                    induction sm using Finset.induction_on with
                    | empty => simp
                    | @insert m sm hm ihm =>
                      rw [sum_insert hm, sum_insert hm, mul_add, Nat.add_mod, ihm,
                        ← mul_assoc (p ^ ℓ.val), Nat.mul_mod (houWeight p f ℓ (k i m)),
                        houWeight_mod_eq hp2 hf1 ℓ (k i m), ← Nat.mul_mod, ← Nat.add_mod]
                  rw [hinner, ← Nat.add_mod]
              exact houter I
            rw [hmod_eq, Nat.mul_mod, hu_d, mul_zero, Nat.zero_mod]
          exact Nat.le_of_dvd hw_pos hw_dvd
        have hsum_V1 : n₁ * (q - 1) ≤ (q - 1) * ∑ i ∈ I, d i * K_i i := by
          calc n₁ * (q - 1)
              = ∑ _v ∈ V₁, (q - 1) := by rw [sum_const, smul_eq_mul]
            _ ≤ ∑ v ∈ V₁, ∑ i ∈ I, ∑ m ∈ (P i).support, houWeight p f ℓ (k i m) * m v :=
                Finset.sum_le_sum hv_ge
            _ = ∑ i ∈ I, ∑ m ∈ (P i).support, houWeight p f ℓ (k i m) * (∑ v ∈ V₁, m v) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
            _ ≤ ∑ i ∈ I, ∑ m ∈ (P i).support, houWeight p f ℓ (k i m) * d i := by
                refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun m hm =>
                  Nat.mul_le_mul_left _ ?_
                have hmv_univ : (∑ v ∈ V₁, m v) ≤ ∑ v : Fin n, m v :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
                have hm_deg : (∑ v : Fin n, m v) ≤ (P i).totalDegree := by
                  have hsupp : m.sum (fun _ e => e) = ∑ v : Fin n, m v :=
                    Finsupp.sum_fintype m _ (fun _ => rfl)
                  rw [← hsupp, MvPolynomial.totalDegree]
                  exact Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) hm
                exact hmv_univ.trans (hm_deg.trans (hdeg i))
            _ = ∑ i ∈ I, d i * S_i i := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← Finset.sum_mul, mul_comm]
            _ = (q - 1) * ∑ i ∈ I, d i * K_i i := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i hi => ?_
                rw [hSK i hi]; ring
        have hn1_le : n₁ ≤ ∑ i ∈ I, d i * K_i i := by
          rw [mul_comm] at hsum_V1
          exact le_of_mul_le_mul_left hsum_V1 (by omega : 0 < q - 1)
        have hdiff_le : n₁ - ∑ i ∈ I, d i ≤ D * (∑ i ∈ I, (K_i i - 1)) := by
          have hsplit_K : (∑ i ∈ I, d i * K_i i) =
              (∑ i ∈ I, d i) + ∑ i ∈ I, d i * (K_i i - 1) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i hi => ?_
            have := hK_pos i hi
            calc d i * K_i i = d i * (1 + (K_i i - 1)) := by congr 1; omega
              _ = d i + d i * (K_i i - 1) := by ring
          have hd_le_D : (∑ i ∈ I, d i * (K_i i - 1)) ≤ D * ∑ i ∈ I, (K_i i - 1) := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hdD i)
          omega
        have hceil_le : (n₁ - ∑ i ∈ I, d i + D - 1) / D ≤ ∑ i ∈ I, (K_i i - 1) := by
          refine (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < D)).mpr ?_
          omega
        have hK_sum : (∑ i ∈ I, (K_i i - 1)) + I.card = ∑ i ∈ I, K_i i := by
          have : I.card = ∑ _i ∈ I, 1 := by simp
          rw [this, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i hi => by have := hK_pos i hi; omega
        have hK_ge : (n₁ - ∑ i ∈ I, d i + D - 1) / D + I.card ≤ ∑ i ∈ I, K_i i := by omega
        calc ((n₁ - ∑ i ∈ I, d i + D - 1) / D + I.card) * (q - 1)
            ≤ (∑ i ∈ I, K_i i) * (q - 1) := Nat.mul_le_mul_right _ hK_ge
          _ = ∑ i ∈ I, S_i i := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun i hi => (hSK i hi).symm
      have hsum_ℓ :
          f * (((n₁ - ∑ i ∈ I, d i + D - 1) / D + I.card) * (q - 1)) ≤
            ∑ i ∈ I, ∑ m ∈ (P i).support, ∑ ℓ : Fin f, houWeight p f ℓ (k i m) := by
        calc f * (((n₁ - ∑ i ∈ I, d i + D - 1) / D + I.card) * (q - 1))
            = ∑ _ℓ : Fin f, (((n₁ - ∑ i ∈ I, d i + D - 1) / D + I.card) * (q - 1)) := by
              rw [sum_const, card_fin, smul_eq_mul]
          _ ≤ ∑ ℓ : Fin f, ∑ i ∈ I, ∑ m ∈ (P i).support, houWeight p f ℓ (k i m) :=
              Finset.sum_le_sum fun ℓ _ => hper_ℓ ℓ
          _ = ∑ i ∈ I, ∑ m ∈ (P i).support, ∑ ℓ : Fin f, houWeight p f ℓ (k i m) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      have hmul_p1 := Nat.mul_le_mul_left (p - 1) hsum_ℓ
      have hrhs_p3 : (p - 1) *
          (∑ i ∈ I, ∑ m ∈ (P i).support, ∑ ℓ : Fin f, houWeight p f ℓ (k i m)) =
          (q - 1) * ((p - 1) * V_mult + I.card * (f * (p - 1))) := by
        rw [Finset.mul_sum]
        have hstep : (∑ i ∈ I, (p - 1) *
            ∑ m ∈ (P i).support, ∑ ℓ : Fin f, houWeight p f ℓ (k i m)) =
            ∑ i ∈ I, ∑ m ∈ (P i).support, (q - 1) * digitSum p (k i m) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ => sum_houWeight_eq hp2 hf1 (k i m)
        rw [hstep]
        simp_rw [← Finset.mul_sum]
        rw [hV_mult]
      rw [hrhs_p3] at hmul_p1
      have hcancel : (p - 1) * (f * ((n₁ - ∑ i ∈ I, d i + D - 1) / D + I.card)) ≤
          (p - 1) * V_mult + I.card * (f * (p - 1)) := by
        have hrew : (p - 1) * (f * (((n₁ - ∑ i ∈ I, d i + D - 1) / D + I.card) * (q - 1))) =
            (q - 1) * ((p - 1) * (f * ((n₁ - ∑ i ∈ I, d i + D - 1) / D + I.card))) := by ring
        rw [hrew] at hmul_p1
        exact le_of_mul_le_mul_left hmul_p1 (by omega : 0 < q - 1)
      have hV_lb : f * ((n₁ - ∑ i ∈ I, d i + D - 1) / D) ≤ V_mult := by
        have hrew : (p - 1) * (f * ((n₁ - ∑ i ∈ I, d i + D - 1) / D + I.card)) =
            (p - 1) * (f * ((n₁ - ∑ i ∈ I, d i + D - 1) / D)) + I.card * (f * (p - 1)) := by ring
        rw [hrew] at hcancel
        have hle := Nat.le_of_add_le_add_right hcancel
        exact le_of_mul_le_mul_left hle (by omega : 0 < p - 1)
      have hsumI_le : (∑ i ∈ I, d i) ≤ ∑ i : Fin r, d i :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have hμ_split : μ ≤ n₀ + (n₁ - ∑ i ∈ I, d i + D - 1) / D := by
        dsimp only [μ]
        have hrw : n₀ + (n₁ - ∑ i ∈ I, d i + D - 1) / D =
            ((n₁ - ∑ i ∈ I, d i + D - 1) + D * n₀) / D := by
          rw [Nat.add_mul_div_left _ _ (by omega : 0 < D), add_comm]
        rw [hrw]
        refine Nat.div_le_div_right ?_
        have h1 : n₀ ≤ D * n₀ := Nat.le_mul_of_pos_left n₀ hD
        omega
      calc f * μ ≤ f * (n₀ + (n₁ - ∑ i ∈ I, d i + D - 1) / D) := Nat.mul_le_mul_left f hμ_split
        _ = f * n₀ + f * ((n₁ - ∑ i ∈ I, d i + D - 1) / D) := by ring
        _ ≤ f * n₀ + V_mult := Nat.add_le_add_left hV_lb _
    · -- Moreno-Moreno branch
      intro W hW w hw hwW
      set μ := (f * (n - ∑ i : Fin r, w i) + W - 1) / W
      have hμ_le : μ ≤ f * n := by
        dsimp only [μ]
        refine (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < W)).mpr ?_
        have h1 : f * (n - ∑ i : Fin r, w i) ≤ f * n :=
          Nat.mul_le_mul_left f (Nat.sub_le _ _)
        have h2 : f * n ≤ W * (f * n) := Nat.le_mul_of_pos_left _ hW
        omega
      refine hmaster μ hμ_le ?_
      intro I hI_ne _ M _ k hk_sum hu_dvd V_mult hV_mult
      set n₀ := (univ.filter fun v : Fin n =>
        (∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v) = 0).card
      set n₁ := (univ.filter fun v : Fin n =>
        0 < ∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v).card
      have hn_part : n₀ + n₁ = n :=
        card_zero_add_card_pos_eq_n fun v => ∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v
      set N := q ^ (M - 1) * (q - 1)
      have hds_N : digitSum p N = f * (p - 1) := by
        dsimp only [N, q]
        rw [← pow_mul, mul_comm (p ^ (f * (M - 1))),
          digitSum_mul_pow hp2 (p ^ f - 1) (f * (M - 1)), digitSum_pow_sub_one hp2 f]
      let S_i (i : Fin r) : ℕ := ∑ m ∈ (P i).support, digitSum p (k i m)
      have hSi_ge : ∀ i ∈ I, f * (p - 1) ≤ S_i i := fun i hi => by
        rw [← hds_N, ← hk_sum i hi]
        exact digitSum_sum_le hp2 (P i).support (k i)
      let V₁ := univ.filter fun v : Fin n =>
        0 < ∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v
      have hv_carry : ∀ v ∈ V₁,
          f * (p - 1) ≤ ∑ i ∈ I, ∑ m ∈ (P i).support, digitSum p (k i m) * digitSum p (m v) := by
        intro v hv
        have hu_pos : 0 < ∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v := (mem_filter.mp hv).right
        have hu_d : (p ^ f - 1) ∣ ∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v :=
          (hu_dvd v).resolve_left (by omega)
        calc f * (p - 1)
            ≤ digitSum p (∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v) :=
              mul_sub_one_le_digitSum_of_pow_sub_one_dvd hp2 hf1 hu_pos hu_d
          _ ≤ ∑ i ∈ I, digitSum p (∑ m ∈ (P i).support, k i m * m v) :=
              digitSum_sum_le hp2 I _
          _ ≤ ∑ i ∈ I, ∑ m ∈ (P i).support, digitSum p (k i m * m v) :=
              Finset.sum_le_sum fun i _ => digitSum_sum_le hp2 (P i).support _
          _ ≤ ∑ i ∈ I, ∑ m ∈ (P i).support, digitSum p (k i m) * digitSum p (m v) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun m _ => digitSum_mul_le hp2 _ _
      have hsum_V1 : n₁ * (f * (p - 1)) ≤ ∑ i ∈ I, w i * S_i i := by
        calc n₁ * (f * (p - 1))
            = ∑ _v ∈ V₁, (f * (p - 1)) := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ v ∈ V₁, ∑ i ∈ I, ∑ m ∈ (P i).support,
                digitSum p (k i m) * digitSum p (m v) := Finset.sum_le_sum hv_carry
          _ = ∑ i ∈ I, ∑ m ∈ (P i).support,
                digitSum p (k i m) * (∑ v ∈ V₁, digitSum p (m v)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
          _ ≤ ∑ i ∈ I, ∑ m ∈ (P i).support, digitSum p (k i m) * w i := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun m hm =>
                Nat.mul_le_mul_left _ ?_
              have h1 : (∑ v ∈ V₁, digitSum p (m v)) ≤ ∑ v : Fin n, digitSum p (m v) :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
              have h2 : (∑ v : Fin n, digitSum p (m v)) = frobeniusPWeight p m :=
                (Finsupp.sum_fintype m _ (fun _ => digitSum_zero p)).symm
              rw [h2] at h1
              exact h1.trans ((Finset.le_sup hm).trans (hw i))
          _ = ∑ i ∈ I, w i * S_i i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_mul, mul_comm]
      have hsplit_S : (∑ i ∈ I, w i * S_i i) =
          (∑ i ∈ I, w i) * (f * (p - 1)) + ∑ i ∈ I, w i * (S_i i - f * (p - 1)) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hge := hSi_ge i hi
        calc w i * S_i i = w i * (f * (p - 1) + (S_i i - f * (p - 1))) := by congr 1; omega
          _ = w i * (f * (p - 1)) + w i * (S_i i - f * (p - 1)) := by ring
      have hexcess_sum : (∑ i ∈ I, (S_i i - f * (p - 1))) = (p - 1) * V_mult := by
        have hadd : (∑ i ∈ I, (S_i i - f * (p - 1))) + I.card * (f * (p - 1)) =
            ∑ i ∈ I, S_i i := by
          have hc : I.card * (f * (p - 1)) = ∑ _i ∈ I, (f * (p - 1)) := by
            rw [sum_const, smul_eq_mul]
          rw [hc, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i hi => by have := hSi_ge i hi; omega
        change (p - 1) * V_mult + I.card * (f * (p - 1)) = ∑ i ∈ I, S_i i at hV_mult
        omega
      have hw_bound : (n₁ - ∑ i ∈ I, w i) * (f * (p - 1)) ≤ W * ((p - 1) * V_mult) := by
        have hW_le : (∑ i ∈ I, w i * (S_i i - f * (p - 1))) ≤
            W * ∑ i ∈ I, (S_i i - f * (p - 1)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hwW i)
        rw [hexcess_sum] at hW_le
        rw [hsplit_S] at hsum_V1
        have hsub : (n₁ - ∑ i ∈ I, w i) * (f * (p - 1)) ≤
            ∑ i ∈ I, w i * (S_i i - f * (p - 1)) := by
          rcases le_or_gt n₁ (∑ i ∈ I, w i) with hle | hgt
          · rw [Nat.sub_eq_zero_of_le hle, zero_mul]; exact Nat.zero_le _
          · rw [Nat.sub_mul]; omega
        exact hsub.trans hW_le
      have hf_le_WV : f * (n₁ - ∑ i ∈ I, w i) ≤ W * V_mult := by
        have hrew1 : (n₁ - ∑ i ∈ I, w i) * (f * (p - 1)) =
            (p - 1) * (f * (n₁ - ∑ i ∈ I, w i)) := by ring
        have hrew2 : W * ((p - 1) * V_mult) = (p - 1) * (W * V_mult) := by ring
        rw [hrew1, hrew2] at hw_bound
        exact le_of_mul_le_mul_left hw_bound (by omega : 0 < p - 1)
      have hV_lb : (f * (n₁ - ∑ i ∈ I, w i) + W - 1) / W ≤ V_mult := by
        refine (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < W)).mpr ?_
        omega
      have hsumI_le : (∑ i ∈ I, w i) ≤ ∑ i : Fin r, w i :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      dsimp only [μ]
      have hrw : f * n₀ + V_mult ≥ f * n₀ + (f * (n₁ - ∑ i ∈ I, w i) + W - 1) / W :=
        Nat.add_le_add_left hV_lb _
      have hrw2 : f * n₀ + (f * (n₁ - ∑ i ∈ I, w i) + W - 1) / W =
          ((f * (n₁ - ∑ i ∈ I, w i) + W - 1) + W * (f * n₀)) / W := by
        rw [Nat.add_mul_div_left _ _ (by omega : 0 < W), add_comm]
      refine le_trans ?_ hrw
      rw [hrw2]
      refine Nat.div_le_div_right ?_
      have hW_n0 : f * n₀ ≤ W * (f * n₀) := Nat.le_mul_of_pos_left _ hW
      have hf_split : f * (n - ∑ i : Fin r, w i) ≤ f * n₀ + f * (n₁ - ∑ i ∈ I, w i) := by
        rw [← mul_add]
        exact Nat.mul_le_mul_left f (by omega)
      omega
  -- Now prove `hmaster` using the Teichmüller lift ring `R`!
  intro target htarget_le hcomb
  -- If any `P i` is a nonzero constant, `#Z = 0` and divisibility is immediate.
  by_cases hconst : ∃ i : Fin r, P i ≠ 0 ∧ P i = C (P i).constantCoeff
  · obtain ⟨i₀, hi₀_ne, hi₀_c⟩ := hconst
    have hc_ne : (P i₀).constantCoeff ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hi₀_c; exact hi₀_ne hi₀_c
    have hempty : {x : Fin n → K | ∀ i : Fin r, eval x (P i) = 0} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
      refine ⟨i₀, ?_⟩
      rw [hi₀_c, eval_C]
      exact hc_ne
    rw [hempty, Set.ncard_empty]
    exact dvd_zero _
  · obtain ⟨R, _, π, hπ_surj, hker, hreflect⟩ := exists_unramified_lift_ring K (p := p)
    set M := target + 1
    have hM1 : 1 ≤ M := Nat.succ_pos _
    choose lift₀ hlift₀ using hπ_surj
    -- Teichmüller representative τ(a) = 0 if a = 0 else (lift₀ a)^(q^M)
    let τ : K → R := fun a => if a = 0 then 0 else (lift₀ a) ^ (q ^ M)
    have hπ_τ : ∀ a : K, π (τ a) = a := fun a => by
      dsimp only [τ]
      split_ifs with ha
      · subst ha; exact map_zero π
      · rw [map_pow, hlift₀ a]
        have hpow_card : ∀ t : ℕ, a ^ (q ^ t) = a := by
          intro t
          induction t with
          | zero => simp
          | succ t ih =>
            rw [pow_succ', pow_mul]
            have h1 : a ^ q = a := hcard ▸ FiniteField.pow_card a
            rw [h1, ih]
        exact hpow_card M
    -- Congruence lifting helper: π x = π y → (p : R) ^ M ∣ x ^ (q ^ (M - 1)) - y ^ (q ^ (M - 1))
    have hcong_qM1 : ∀ x y : R, π x = π y →
        (p : R) ^ M ∣ x ^ (q ^ (M - 1)) - y ^ (q ^ (M - 1)) := by
      intro x y hxy
      have hdvd1 : (p : R) ∣ x - y := (hker (x - y)).mp (by rw [map_sub, hxy, sub_self])
      have hdvd_f : (p : R) ^ (f * (M - 1) + 1) ∣
          x ^ (p ^ (f * (M - 1))) - y ^ (p ^ (f * (M - 1))) :=
        pow_p_pow_sub_dvd hp_prime hdvd1 (f * (M - 1))
      have hq_pow : p ^ (f * (M - 1)) = q ^ (M - 1) := by dsimp [q]; rw [pow_mul]
      rw [hq_pow] at hdvd_f
      have hM_le : M ≤ f * (M - 1) + 1 := by
        have : 1 * (M - 1) ≤ f * (M - 1) := Nat.mul_le_mul_right _ hf1
        omega
      exact (pow_dvd_pow (p : R) hM_le).trans hdvd_f
    have hcong_qM : ∀ x y : R, π x = π y → (p : R) ^ M ∣ x ^ (q ^ M) - y ^ (q ^ M) := by
      intro x y hxy
      have h1 := hcong_qM1 (x ^ q) (y ^ q) (by rw [map_pow, map_pow, hxy])
      have hq_exp : q * q ^ (M - 1) = q ^ M := by
        rw [← pow_succ', Nat.sub_add_cancel hM1]
      have hpow_x : (x ^ q) ^ q ^ (M - 1) = x ^ q ^ M := by rw [← pow_mul, hq_exp]
      have hpow_y : (y ^ q) ^ q ^ (M - 1) = y ^ q ^ M := by rw [← pow_mul, hq_exp]
      rwa [hpow_x, hpow_y] at h1
    have hτ_mul : ∀ a b : K, (p : R) ^ M ∣ τ (a * b) - τ a * τ b := by
      intro a b
      by_cases ha : a = 0
      · subst ha; simp [τ]
      · by_cases hb : b = 0
        · subst hb; simp [τ]
        · have hab : a * b ≠ 0 := mul_ne_zero ha hb
          dsimp only [τ]
          rw [ite_eq_right hab, ite_eq_right ha, ite_eq_right hb, ← mul_pow]
          exact hcong_qM (lift₀ (a * b)) (lift₀ a * lift₀ b)
            (by rw [hlift₀, map_mul, hlift₀, hlift₀])
    -- Character sum over K
    have hchar_sum : ∀ u : ℕ,
        (u = 0 → (∑ a : K, τ a ^ u) = (p : R) ^ f) ∧
        (0 < u → ¬ (q - 1) ∣ u → (p : R) ^ M ∣ ∑ a : K, τ a ^ u) := by
      intro u
      refine ⟨fun hu0 => ?_, fun hu_pos hu_ndvd => ?_⟩
      · subst u
        simp only [pow_zero, sum_const, card_univ, hcard, nsmul_eq_mul, mul_one]
        exact Nat.cast_pow p f
      · obtain ⟨g, hg_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
        have hcard_units : Nat.card Kˣ = q - 1 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_units, hcard]
        rw [hcard_units] at hg_ord
        have hgu_ne1 : g ^ u ≠ 1 := fun h1 =>
          hu_ndvd (hg_ord ▸ orderOf_dvd_iff_pow_eq_one.mpr h1)
        let α : K := (g : K)
        have hα_ne0 : α ≠ 0 := Units.ne_zero g
        have hαu_ne1 : α ^ u ≠ 1 := by
          intro h1
          apply hgu_ne1
          ext
          simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h1
        set S_u : R := ∑ a : K, τ a ^ u
        -- Reindex `a ↦ α * a`
        have hbij : S_u = ∑ a : K, τ (α * a) ^ u :=
          (Equiv.sum_comp (Equiv.mulLeft₀ α hα_ne0) (fun x => τ x ^ u)).symm
        have hdiff_dvd : (p : R) ^ M ∣ (τ α ^ u - 1) * S_u := by
          have hrw : (τ α ^ u - 1) * S_u = ∑ a : K, (τ α ^ u * τ a ^ u - τ (α * a) ^ u) := by
            rw [sub_mul, one_mul, Finset.mul_sum, hbij, ← Finset.sum_sub_distrib]
          rw [hrw]
          refine Finset.dvd_sum fun a _ => ?_
          rw [← mul_pow]
          have hsub_dvd : (p : R) ^ M ∣ τ α * τ a - τ (α * a) := by
            have := dvd_neg.mpr (hτ_mul α a)
            rwa [neg_sub] at this
          exact dvd_trans hsub_dvd (sub_dvd_pow_sub_pow (τ α * τ a) (τ (α * a)) u)
        -- Invert `τ α ^ u - 1` modulo `p ^ M`
        have hπ_unit : π (τ α ^ u - 1) = α ^ u - 1 := by
          rw [map_sub, map_pow, hπ_τ, map_one]
        have hne0_K : α ^ u - 1 ≠ 0 := sub_ne_zero.mpr hαu_ne1
        let inv₀ : R := lift₀ (α ^ u - 1)⁻¹
        have hinv₀ : π inv₀ = (α ^ u - 1)⁻¹ := hlift₀ (α ^ u - 1)⁻¹
        have hπ_one : π (1 - inv₀ * (τ α ^ u - 1)) = 0 := by
          rw [map_sub, map_one, map_mul, hinv₀, hπ_unit, inv_mul_cancel₀ hne0_K, sub_self]
        obtain ⟨w, hw⟩ := (hker _).mp hπ_one
        have hid_inv :
            (∑ j ∈ range M, ((p : R) * w) ^ j) * inv₀ * (τ α ^ u - 1) =
              1 - (p : R) ^ M * w ^ M := by
          have h1 : inv₀ * (τ α ^ u - 1) = 1 - (p : R) * w := by linear_combination -hw
          calc (∑ j ∈ range M, ((p : R) * w) ^ j) * inv₀ * (τ α ^ u - 1)
              = (∑ j ∈ range M, ((p : R) * w) ^ j) * (1 - (p : R) * w) := by
                rw [mul_assoc, h1]
            _ = 1 - ((p : R) * w) ^ M := geom_sum_mul_neg ((p : R) * w) M
            _ = 1 - (p : R) ^ M * w ^ M := by rw [mul_pow]
        have hSu_eq : S_u =
            (∑ j ∈ range M, ((p : R) * w) ^ j) * inv₀ * ((τ α ^ u - 1) * S_u) +
              (p : R) ^ M * (w ^ M * S_u) := by
          calc S_u = (1 - (p : R) ^ M * w ^ M) * S_u + (p : R) ^ M * (w ^ M * S_u) := by ring
            _ = ((∑ j ∈ range M, ((p : R) * w) ^ j) * inv₀ * (τ α ^ u - 1)) * S_u +
                  (p : R) ^ M * (w ^ M * S_u) := by rw [hid_inv]
            _ = (∑ j ∈ range M, ((p : R) * w) ^ j) * inv₀ * ((τ α ^ u - 1) * S_u) +
                  (p : R) ^ M * (w ^ M * S_u) := by ring
        rw [hSu_eq]
        exact dvd_add (dvd_mul_of_dvd_right hdiff_dvd _) (dvd_mul_right _ _)
    let I₀ : Finset (Fin r) := univ.filter fun i => P i ≠ 0
    let Q (i : Fin r) : MvPolynomial (Fin n) R :=
      ∑ m ∈ (P i).support, C (τ ((P i).coeff m)) * monomial m 1
    have hmap_Q : ∀ i : Fin r, (Q i).map π = P i := fun i => by
      dsimp only [Q]
      rw [map_sum]
      conv_rhs => rw [(P i).as_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, MvPolynomial.map_C, hπ_τ, MvPolynomial.map_monomial, map_one,
        C_mul_monomial, mul_one]
    set N := q ^ (M - 1) * (q - 1)
    have hM_le_N : M ≤ N := by
      have hpow_k : ∀ k : ℕ, k + 1 ≤ 2 ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ']
          have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          omega
      have hpow_ge : M ≤ 2 ^ (M - 1) * 1 := by
        rw [mul_one, show M = (M - 1) + 1 by omega]
        exact hpow_k (M - 1)
      exact hpow_ge.trans (Nat.mul_le_mul (Nat.pow_le_pow_left hq2 _) (by omega))
    have hind_pt : ∀ (a : Fin n → K) (i : Fin r),
        (eval a (P i) = 0 → (p : R) ^ M ∣ eval (τ ∘ a) (Q i) ^ N) ∧
        (eval a (P i) ≠ 0 → (p : R) ^ M ∣ eval (τ ∘ a) (Q i) ^ N - 1) := by
      intro a i
      have hπ_ev : π (eval (τ ∘ a) (Q i)) = eval a (P i) := by
        have h1 := MvPolynomial.map_eval π (τ ∘ a) (Q i)
        have hcomp : ⇑π ∘ (τ ∘ a) = a := funext fun v => hπ_τ (a v)
        rwa [hcomp, hmap_Q i] at h1
      refine ⟨fun hz => ?_, fun hnz => ?_⟩
      · have hd1 : (p : R) ∣ eval (τ ∘ a) (Q i) := (hker _).mp (hπ_ev.trans hz)
        exact (pow_dvd_pow (p : R) hM_le_N).trans (pow_dvd_pow_of_dvd hd1 N)
      · set b := eval a (P i)
        have h1 : (p : R) ^ M ∣ eval (τ ∘ a) (Q i) ^ (q ^ (M - 1)) - (lift₀ b) ^ (q ^ (M - 1)) :=
          hcong_qM1 _ _ (hπ_ev.trans (hlift₀ b).symm)
        have h2 : (p : R) ^ M ∣
            (eval (τ ∘ a) (Q i) ^ (q ^ (M - 1))) ^ (q - 1) -
              ((lift₀ b) ^ (q ^ (M - 1))) ^ (q - 1) :=
          dvd_trans h1 (sub_dvd_pow_sub_pow _ _ (q - 1))
        have h3 : (p : R) ^ M ∣ ((lift₀ b) ^ (q - 1)) ^ (q ^ (M - 1)) - 1 ^ (q ^ (M - 1)) := by
          refine hcong_qM1 ((lift₀ b) ^ (q - 1)) 1 ?_
          rw [map_pow, hlift₀ b, map_one, ← hcard]
          exact FiniteField.pow_card_sub_one_eq_one b hnz
        rw [one_pow, ← pow_mul, mul_comm (q - 1), pow_mul] at h3
        rw [← pow_mul] at h2
        have hsum := dvd_add h2 h3
        rwa [sub_add_sub_cancel] at hsum
    set Zfin : Finset (Fin n → K) := univ.filter fun a => ∀ i : Fin r, eval a (P i) = 0
    have hZ_ncard : Set.ncard {x : Fin n → K | ∀ i : Fin r, eval x (P i) = 0} = Zfin.card := by
      have hset : ({x : Fin n → K | ∀ i : Fin r, eval x (P i) = 0} : Set (Fin n → K)) = ↑Zfin := by
        ext x; simp [Zfin]
      rw [hset, Set.ncard_coe_finset]
    rw [hZ_ncard, ← hreflect Zfin.card target]
    have hpt_ie : ∀ a : Fin n → K,
        (p : R) ^ M ∣
          (∏ i ∈ I₀, (1 - eval (τ ∘ a) (Q i) ^ N)) - (if a ∈ Zfin then (1 : R) else 0) := by
      intro a
      by_cases haZ : a ∈ Zfin
      · rw [ite_eq_left haZ]
        have hall0 : ∀ i ∈ I₀, eval a (P i) = 0 := fun i _ => (mem_filter.mp haZ).right i
        refine prod_sub_one_dvd I₀ ((p : R) ^ M) _ fun i hi => ?_
        have hd := (hind_pt a i).left (hall0 i hi)
        have : (1 - eval (τ ∘ a) (Q i) ^ N) - 1 = -(eval (τ ∘ a) (Q i) ^ N) := by ring
        rw [this]
        exact dvd_neg.mpr hd
      · rw [ite_eq_right haZ, sub_zero]
        have hnot : ¬ ∀ i : Fin r, eval a (P i) = 0 := by
          simpa only [Zfin, mem_filter, mem_univ, true_and] using haZ
        push Not at hnot
        obtain ⟨i₀, hi₀_nz⟩ := hnot
        have hi₀_mem : i₀ ∈ I₀ := mem_filter.mpr ⟨mem_univ _, fun h0 => by
          rw [h0, map_zero] at hi₀_nz; exact hi₀_nz rfl⟩
        have hd := (hind_pt a i₀).right hi₀_nz
        have h1 : (p : R) ^ M ∣ (1 - eval (τ ∘ a) (Q i₀) ^ N) := by
          have : 1 - eval (τ ∘ a) (Q i₀) ^ N = -(eval (τ ∘ a) (Q i₀) ^ N - 1) := by ring
          rw [this]; exact dvd_neg.mpr hd
        exact dvd_trans h1 (Finset.dvd_prod_of_mem _ hi₀_mem)
    have hsum_ie : (p : R) ^ M ∣
        (∑ a : Fin n → K, ∏ i ∈ I₀, (1 - eval (τ ∘ a) (Q i) ^ N)) - (Zfin.card : R) := by
      have hcard_eq : (Zfin.card : R) = ∑ a : Fin n → K, if a ∈ Zfin then (1 : R) else 0 := by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
      rw [hcard_eq, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun a _ => hpt_ie a
    have hexpand_ie : (∑ a : Fin n → K, ∏ i ∈ I₀, (1 - eval (τ ∘ a) (Q i) ^ N)) =
        ∑ I ∈ I₀.powerset, (-1 : R) ^ I.card *
          ∑ a : Fin n → K, ∏ i ∈ I, eval (τ ∘ a) (Q i) ^ N := by
      have hpt : ∀ (a : Fin n → K) (s : Finset (Fin r)),
          (∏ i ∈ s, (1 - eval (τ ∘ a) (Q i) ^ N)) =
            ∑ I ∈ s.powerset, (-1 : R) ^ I.card * ∏ i ∈ I, eval (τ ∘ a) (Q i) ^ N := by
        intro a s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert j s hj ih =>
          rw [prod_insert hj, ih, Finset.sum_powerset_insert hj, sub_mul, one_mul, Finset.mul_sum,
            sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          refine Finset.sum_congr rfl fun I hI => ?_
          have hjI : j ∉ I := fun hmem => hj (mem_powerset.mp hI hmem)
          rw [card_insert_of_notMem hjI, prod_insert hjI, pow_succ]
          ring
      simp_rw [hpt _ I₀]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun I _ => (Finset.mul_sum _ _ _).symm
    -- Show `(p : R) ^ target` divides the expanded sum
    have htarget_dvd_sum : (p : R) ^ target ∣
        ∑ I ∈ I₀.powerset, (-1 : R) ^ I.card *
          ∑ a : Fin n → K, ∏ i ∈ I, eval (τ ∘ a) (Q i) ^ N := by
      refine Finset.dvd_sum fun I hI_pow => ?_
      refine dvd_mul_of_dvd_right ?_ _
      have hI_sub : I ⊆ I₀ := mem_powerset.mp hI_pow
      by_cases hI_emp : I = ∅
      · subst hI_emp
        dsimp only [q] at hcard
        simp only [prod_empty, sum_const, card_univ, Fintype.card_fun, hcard, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        push_cast
        rw [← pow_mul]
        exact pow_dvd_pow (p : R) htarget_le
      · have hI_ne : I.Nonempty := Finset.ne_empty_iff_nonempty.mp hI_emp
        have hI_nz : ∀ i ∈ I, P i ≠ 0 := fun i hi => (mem_filter.mp (hI_sub hi)).right
        have heval_Qi : ∀ (a : Fin n → K) (i : Fin r),
            eval (τ ∘ a) (Q i) ^ N =
              ∑ km ∈ (P i).support.piAntidiag N,
                (Nat.multinomial (P i).support km : R) *
                  (∏ m ∈ (P i).support,
                    (τ ((P i).coeff m) * ∏ v : Fin n, τ (a v) ^ m v) ^ km m) := by
          intro a i
          dsimp only [Q]
          rw [map_sum, Finset.sum_pow_eq_sum_piAntidiag]
          refine Finset.sum_congr rfl fun km _ => ?_
          congr 1
          refine Finset.prod_congr rfl fun m _ => ?_
          rw [eval_mul, eval_C, eval_monomial, one_mul,
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
          rfl
        have hswap_a : (∑ a : Fin n → K, ∏ i ∈ I, eval (τ ∘ a) (Q i) ^ N) =
            ∑ k ∈ Finset.pi I (fun i => (P i).support.piAntidiag N),
              (∏ x ∈ I.attach,
                (Nat.multinomial (P x.val).support (k x.val x.property) : R)) *
                (∏ x ∈ I.attach, ∏ m ∈ (P x.val).support,
                  τ ((P x.val).coeff m) ^ k x.val x.property m) *
                (∏ v : Fin n, ∑ b : K,
                  τ b ^ (∑ x ∈ I.attach, ∑ m ∈ (P x.val).support, k x.val x.property m * m v)) := by
          have hexp_a : ∀ a : Fin n → K,
              (∏ i ∈ I, eval (τ ∘ a) (Q i) ^ N) =
                ∑ k ∈ Finset.pi I (fun i => (P i).support.piAntidiag N),
                  ∏ x ∈ I.attach,
                    (Nat.multinomial (P x.val).support (k x.val x.property) : R) *
                      ∏ m ∈ (P x.val).support,
                        (τ ((P x.val).coeff m) * ∏ v : Fin n, τ (a v) ^ m v) ^
                          (k x.val x.property) m := fun a => by
            rw [Finset.prod_congr rfl fun i _ => heval_Qi a i]
            exact Finset.prod_sum I (fun i => (P i).support.piAntidiag N)
              (fun i km => (Nat.multinomial (P i).support km : R) *
                ∏ m ∈ (P i).support,
                  (τ ((P i).coeff m) * ∏ v : Fin n, τ (a v) ^ m v) ^ km m)
          simp_rw [hexp_a]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hterm_a : ∀ a : Fin n → K,
              (∏ x ∈ I.attach,
                (Nat.multinomial (P x.val).support (k x.val x.property) : R) *
                  ∏ m ∈ (P x.val).support,
                    (τ ((P x.val).coeff m) * ∏ v : Fin n, τ (a v) ^ m v) ^
                      k x.val x.property m) =
              ((∏ x ∈ I.attach,
                (Nat.multinomial (P x.val).support (k x.val x.property) : R)) *
                (∏ x ∈ I.attach, ∏ m ∈ (P x.val).support,
                  τ ((P x.val).coeff m) ^ k x.val x.property m)) *
                ∏ v : Fin n, τ (a v) ^
                  (∑ x ∈ I.attach, ∑ m ∈ (P x.val).support, k x.val x.property m * m v) := by
            intro a
            rw [Finset.prod_mul_distrib, mul_assoc]
            congr 1
            have hstep_m : ∀ x ∈ I.attach,
                (∏ m ∈ (P x.val).support,
                  (τ ((P x.val).coeff m) * ∏ v : Fin n, τ (a v) ^ m v) ^ k x.val x.property m) =
                (∏ m ∈ (P x.val).support, τ ((P x.val).coeff m) ^ k x.val x.property m) *
                  ∏ v : Fin n, τ (a v) ^
                    (∑ m ∈ (P x.val).support, k x.val x.property m * m v) := fun x _ => by
              have hmp : ∀ m ∈ (P x.val).support,
                  (τ ((P x.val).coeff m) * ∏ v : Fin n, τ (a v) ^ m v) ^ k x.val x.property m =
                  τ ((P x.val).coeff m) ^ k x.val x.property m *
                    (∏ v : Fin n, τ (a v) ^ m v) ^ k x.val x.property m :=
                fun _ _ => mul_pow _ _ _
              rw [Finset.prod_congr rfl hmp, Finset.prod_mul_distrib]
              congr 1
              have hinner_pow : ∀ m ∈ (P x.val).support,
                  (∏ v : Fin n, τ (a v) ^ m v) ^ k x.val x.property m =
                    ∏ v : Fin n, τ (a v) ^ (k x.val x.property m * m v) := fun m _ => by
                rw [← Finset.prod_pow]
                exact Finset.prod_congr rfl fun v _ => by rw [← pow_mul, mul_comm]
              rw [Finset.prod_congr rfl hinner_pow, Finset.prod_comm]
              exact Finset.prod_congr rfl fun v _ => Finset.prod_pow_eq_pow_sum _ _ _
            rw [Finset.prod_congr rfl hstep_m, Finset.prod_mul_distrib]
            congr 1
            rw [Finset.prod_comm]
            exact Finset.prod_congr rfl fun v _ => Finset.prod_pow_eq_pow_sum _ _ _
          simp_rw [hterm_a, ← Finset.mul_sum]
          congr 1
          exact (Fintype.prod_sum fun v b =>
            τ b ^ (∑ x ∈ I.attach, ∑ m ∈ (P x.val).support, k x.val x.property m * m v)).symm
        rw [hswap_a]
        refine Finset.dvd_sum fun k hk => ?_
        let k_ext : (i : Fin r) → ((Fin n →₀ ℕ) → ℕ) := fun i m =>
          if hi : i ∈ I then k i hi m else 0
        have hk_sum : ∀ i ∈ I, ∑ m ∈ (P i).support, k_ext i m = N := by
          intro i hi
          have hmem := (Finset.mem_pi.mp hk) i hi
          have heq : (∑ m ∈ (P i).support, k_ext i m) = ∑ m ∈ (P i).support, k i hi m :=
            Finset.sum_congr rfl fun m _ => dite_eq_left hi
          rw [heq]
          exact (Finset.mem_piAntidiag.mp hmem).left
        let u_fn (v : Fin n) : ℕ :=
          ∑ i ∈ I, ∑ m ∈ (P i).support, k_ext i m * m v
        have hu_attach : ∀ v : Fin n,
            (∑ x ∈ I.attach, ∑ m ∈ (P x.val).support, k x.val x.property m * m v) = u_fn v := by
          intro v
          dsimp only [u_fn, k_ext]
          rw [← Finset.sum_attach I]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m _ => ?_
          rw [dite_eq_left x.property]
        simp_rw [hu_attach]
        by_cases hall_dvd : ∀ v : Fin n, u_fn v = 0 ∨ (q - 1) ∣ u_fn v
        · set V₀ := univ.filter fun v : Fin n => u_fn v = 0
          have hprod_char : (p : R) ^ (f * V₀.card) ∣
              ∏ v : Fin n, ∑ b : K, τ b ^ u_fn v := by
            have hsub_prod := Finset.prod_dvd_prod_of_subset V₀ (univ : Finset (Fin n))
              (fun v => ∑ b : K, τ b ^ u_fn v) (subset_univ _)
            refine dvd_trans ?_ hsub_prod
            have heq_V0 : (∏ v ∈ V₀, ∑ b : K, τ b ^ u_fn v) = (p : R) ^ (f * V₀.card) := by
              have hpt0 : ∀ v ∈ V₀, (∑ b : K, τ b ^ u_fn v) = (p : R) ^ f := fun v hv =>
                (hchar_sum (u_fn v)).left (mem_filter.mp hv).right
              rw [Finset.prod_congr rfl hpt0, prod_const, ← pow_mul]
            rw [heq_V0]
          set M_prod : ℕ := ∏ i ∈ I, Nat.multinomial (P i).support (k_ext i)
          have hMprod_cast :
              (∏ x ∈ I.attach,
                (Nat.multinomial (P x.val).support (k x.val x.property) : R)) =
                (M_prod : R) := by
            dsimp only [M_prod, k_ext]
            rw [Nat.cast_prod, ← Finset.prod_attach I]
            refine Finset.prod_congr rfl fun x _ => ?_
            congr 2; funext m; rw [dite_eq_left x.property]
          set V_mult := multiplicity p M_prod
          have hMprod_pos : 0 < M_prod :=
            Finset.prod_pos fun i _ => Nat.multinomial_pos _ _
          have hpV_dvd_nat : p ^ V_mult ∣ M_prod :=
            (Nat.finiteMultiplicity_iff.mpr ⟨hp_prime.ne_one, hMprod_pos⟩)
              |>.pow_dvd_iff_le_multiplicity.mpr le_rfl
          have hpV_dvd_R : (p : R) ^ V_mult ∣ (M_prod : R) :=
            (hreflect M_prod V_mult).mpr hpV_dvd_nat
          have hV_legendre :
              (p - 1) * V_mult + I.card * (f * (p - 1)) =
                ∑ i ∈ I, ∑ m ∈ (P i).support, digitSum p (k_ext i m) := by
            dsimp only [V_mult, M_prod]
            rw [multiplicity_prod_of_pos hp_prime I _ (fun _ _ => Nat.multinomial_pos _ _),
              Finset.mul_sum]
            have hc : I.card * (f * (p - 1)) = ∑ _i ∈ I, (f * (p - 1)) := by
              rw [sum_const, smul_eq_mul]
            rw [hc, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hdsN : digitSum p (∑ m ∈ (P i).support, k_ext i m) = f * (p - 1) := by
              rw [hk_sum i hi]
              dsimp only [N, q]
              rw [← pow_mul, mul_comm (p ^ (f * (M - 1))),
                digitSum_mul_pow hp2 (p ^ f - 1) (f * (M - 1)), digitSum_pow_sub_one hp2 f]
            rw [← hdsN]
            exact sub_one_mul_multiplicity_multinomial hp_prime (P i).support (k_ext i)
          have htarget_comb : target ≤ f * V₀.card + V_mult :=
            hcomb I hI_ne hI_nz M (Nat.lt_succ_self _)
              k_ext hk_sum hall_dvd V_mult hV_legendre
          rw [hMprod_cast]
          have hmul_dvd : (p : R) ^ (V_mult + f * V₀.card) ∣
              (M_prod : R) *
                (∏ x ∈ I.attach, ∏ m ∈ (P x.val).support,
                  τ ((P x.val).coeff m) ^ k x.val x.property m) *
                (∏ v : Fin n, ∑ b : K, τ b ^ u_fn v) := by
            rw [pow_add, mul_assoc]
            exact mul_dvd_mul hpV_dvd_R (dvd_mul_of_dvd_right hprod_char _)
          exact (pow_dvd_pow (p : R) (by omega : target ≤ V_mult + f * V₀.card)).trans hmul_dvd
        · push Not at hall_dvd
          obtain ⟨v₀, hv₀_ne0, hv₀_ndvd⟩ := hall_dvd
          have hv₀_dvd : (p : R) ^ M ∣ ∑ b : K, τ b ^ u_fn v₀ :=
            (hchar_sum (u_fn v₀)).right (Nat.pos_of_ne_zero hv₀_ne0) hv₀_ndvd
          have hprod_dvd : (p : R) ^ M ∣ ∏ v : Fin n, ∑ b : K, τ b ^ u_fn v :=
            dvd_trans hv₀_dvd (Finset.dvd_prod_of_mem _ (mem_univ v₀))
          exact dvd_trans (pow_dvd_pow (p : R) (Nat.le_succ target))
            (dvd_mul_of_dvd_right hprod_dvd _)
    -- Conclude `(p : R) ^ target ∣ (Zfin.card : R)`
    rw [hexpand_ie] at hsum_ie
    have hM_dvd_t : (p : R) ^ target ∣
        (∑ I ∈ I₀.powerset, (-1 : R) ^ I.card *
          ∑ a : Fin n → K, ∏ i ∈ I, eval (τ ∘ a) (Q i) ^ N) - (Zfin.card : R) :=
      (pow_dvd_pow (p : R) (Nat.le_succ target)).trans hsum_ie
    have hsub := dvd_sub htarget_dvd_sum hM_dvd_t
    rwa [sub_sub_cancel] at hsub

private theorem ncard_eval_zero_add_ne_zero (F : Type u) [Field F] [Fintype F]
    {n : ℕ} (P : MvPolynomial (Fin n) F) :
    Set.ncard {x : Fin n → F | eval x P = 0} +
      Set.ncard {x : Fin n → F | eval x P ≠ 0} = Fintype.card F ^ n := by
  classical
  let s0 : Finset (Fin n → F) := univ.filter fun x => eval x P = 0
  let s1 : Finset (Fin n → F) := univ.filter fun x => eval x P ≠ 0
  have hs0 : ({x : Fin n → F | eval x P = 0} : Set (Fin n → F)) = ↑s0 := by ext x; simp [s0]
  have hs1 : ({x : Fin n → F | eval x P ≠ 0} : Set (Fin n → F)) = ↑s1 := by ext x; simp [s1]
  rw [hs0, hs1, Set.ncard_coe_finset, Set.ncard_coe_finset]
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n → F)))
    (fun x : Fin n → F => eval x P = 0)
  rwa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h

end TeichmullerAndHou

/-- **Katz's theorem (1971):** over every finite field `F` (`q = Fintype.card F`), for any `r`
polynomials `P i : MvPolynomial (Fin n) F` with `(P i).totalDegree ≤ d i ≤ D` (`1 ≤ D`), the
prime-power `q ^ ⌈(n - ∑ i, d i) / D⌉` divides the number of common zeros in `Fⁿ`. -/
theorem card_pow_dvd_ncard_common_zeros (F : Type u) [Field F] [Fintype F]
    {n r D : ℕ} (hD : 1 ≤ D) (P : Fin r → MvPolynomial (Fin n) F) (d : Fin r → ℕ)
    (hdeg : ∀ i : Fin r, (P i).totalDegree ≤ d i) (hdD : ∀ i : Fin r, d i ≤ D) :
    Fintype.card F ^ ((n - ∑ i : Fin r, d i + D - 1) / D) ∣
      Set.ncard {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} := by
  obtain ⟨p, _⟩ := CharP.exists F
  obtain ⟨f, hp, hcard⟩ := FiniteField.card F p
  have : Fact p.Prime := ⟨hp⟩
  let : Algebra (ZMod p) F := ZMod.algebra F p
  let : Fintype (GaloisField p f) := Fintype.ofFinite (GaloisField p f)
  let e : F ≃+* GaloisField p f :=
    (GaloisField.algEquivGaloisFieldOfFintype p f hcard).toRingEquiv
  have hcard_K : Fintype.card (GaloisField p f) = p ^ (f : ℕ) :=
    (Fintype.card_congr e.toEquiv).symm.trans hcard
  rw [common_zeros_congr_ringEquiv e P, hcard, ← pow_mul]
  exact (unified_katz_and_morenoMoreno_type0 (GaloisField p f) hcard_K
    (fun i => (P i).map e.toRingHom)).left hD d
    (fun i => (totalDegree_map_ringEquiv e (P i)).le.trans (hdeg i)) hdD

/-- **Ax's theorem (1964):** over every finite field `F` (`q = Fintype.card F`), for every
polynomial `P : MvPolynomial (Fin n) F` of total degree at most `d` (`1 ≤ d`),
`q ^ (⌈n / d⌉ - 1)` divides the number of zeros of `P` in `Fⁿ`. -/
theorem card_pow_dvd_ncard_eval_eq_zero (F : Type u) [Field F] [Fintype F]
    {n d : ℕ} (hd : 1 ≤ d) (P : MvPolynomial (Fin n) F) (hdeg : P.totalDegree ≤ d) :
    Fintype.card F ^ ((n + d - 1) / d - 1) ∣
      Set.ncard {x : Fin n → F | eval x P = 0} := by
  have hkatz := card_pow_dvd_ncard_common_zeros F (r := 1) hd (fun _ => P) (fun _ => d)
    (fun _ => hdeg) (fun _ => le_rfl)
  have hset : {x : Fin n → F | ∀ _i : Fin 1, eval x P = 0} = {x : Fin n → F | eval x P = 0} := by
    ext x; simp
  have hexp : (n - ∑ _i : Fin 1, d + d - 1) / d = (n + d - 1) / d - 1 := by
    rw [sum_const, card_fin, smul_eq_mul, one_mul]
    rcases le_or_gt n d with hle | hgt
    · have h1 : (n - d + d - 1) / d = 0 := by
        rw [Nat.sub_eq_zero_of_le hle, zero_add]
        exact Nat.div_eq_of_lt (by omega)
      have h2 : (n + d - 1) / d ≤ 1 := by
        refine (Nat.div_le_iff_le_mul_add_pred hd).mpr ?_
        omega
      omega
    · have h1 : n + d - 1 = (n - d + d - 1) + d * 1 := by omega
      rw [h1, Nat.add_mul_div_left _ _ hd, Nat.add_sub_cancel]
  rwa [hset, hexp] at hkatz

/-- **Ax–McEliece `q`-ary Reed–Muller weight divisibility:** over every finite field `F`, for every
polynomial `P : MvPolynomial (Fin n) F` of total degree at most `d` (`1 ≤ d`),
`Fintype.card F ^ (⌈n / d⌉ - 1)` divides the Hamming weight `#{x : Fin n → F | eval x P ≠ 0}`. -/
theorem card_pow_dvd_ncard_eval_ne_zero (F : Type u) [Field F] [Fintype F]
    {n d : ℕ} (hd : 1 ≤ d) (P : MvPolynomial (Fin n) F) (hdeg : P.totalDegree ≤ d) :
    Fintype.card F ^ ((n + d - 1) / d - 1) ∣
      Set.ncard {x : Fin n → F | eval x P ≠ 0} := by
  classical
  have h0 := card_pow_dvd_ncard_eval_eq_zero F hd P hdeg
  have hpart := ncard_eval_zero_add_ne_zero F P
  have hexp_le : (n + d - 1) / d - 1 ≤ n := by
    have hnd : n ≤ d * n := Nat.le_mul_of_pos_left n hd
    have hle1 : (n + d - 1) / d ≤ n + 1 :=
      (Nat.div_le_iff_le_mul_add_pred hd).mpr (by rw [mul_add, mul_one]; omega)
    omega
  have hall_dvd : Fintype.card F ^ ((n + d - 1) / d - 1) ∣ Fintype.card F ^ n :=
    pow_dvd_pow _ hexp_le
  rw [← hpart] at hall_dvd
  exact (Nat.dvd_add_right h0).mp hall_dvd

/-- **Moreno–Moreno's `p`-weight theorem (1995):** over every finite field `F` of cardinality
`p ^ f` (`p` prime), for any `r` polynomials `P i : MvPolynomial (Fin n) F` with
`pWeightDegree p (P i) ≤ w i ≤ W` (`1 ≤ W`),
`p ^ ⌈f * (n - ∑ i, w i) / W⌉` divides the number of common zeros in `Fⁿ`. -/
theorem prime_pow_dvd_ncard_common_zeros_of_pWeightDegree_le (F : Type u) [Field F] [Fintype F]
    {p f n r W : ℕ} [Fact p.Prime] (hcard : Fintype.card F = p ^ f) (hW : 1 ≤ W)
    (P : Fin r → MvPolynomial (Fin n) F) (w : Fin r → ℕ)
    (hw : ∀ i : Fin r, pWeightDegree p (P i) ≤ w i) (hwW : ∀ i : Fin r, w i ≤ W) :
    p ^ ((f * (n - ∑ i : Fin r, w i) + W - 1) / W) ∣
      Set.ncard {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} := by
  have : CharP F p := charP_of_card_eq_prime_pow F hcard
  let : Algebra (ZMod p) F := ZMod.algebra F p
  let : Fintype (GaloisField p f) := Fintype.ofFinite (GaloisField p f)
  let e : F ≃+* GaloisField p f :=
    (GaloisField.algEquivGaloisFieldOfFintype p f hcard).toRingEquiv
  have hcard_K : Fintype.card (GaloisField p f) = p ^ f :=
    (Fintype.card_congr e.toEquiv).symm.trans hcard
  rw [common_zeros_congr_ringEquiv e P]
  exact (unified_katz_and_morenoMoreno_type0 (GaloisField p f) hcard_K
    (fun i => (P i).map e.toRingHom)).right hW w
    (fun i => (pWeightDegree_map_ringEquiv e p (P i)).le.trans (hw i)) hwW

/-- **Prime-field Moreno–Moreno specialization (`F = ZMod p`):**
`p ^ ⌈(n - ∑ i, w i) / W⌉` divides the number of common zeros in `(ZMod p)ⁿ`. -/
theorem zmod_prime_pow_dvd_ncard_common_zeros_of_pWeightDegree_le
    {p n r W : ℕ} [Fact p.Prime] (hW : 1 ≤ W)
    (P : Fin r → MvPolynomial (Fin n) (ZMod p)) (w : Fin r → ℕ)
    (hw : ∀ i : Fin r, pWeightDegree p (P i) ≤ w i) (hwW : ∀ i : Fin r, w i ≤ W) :
    p ^ ((n - ∑ i : Fin r, w i + W - 1) / W) ∣
      Set.ncard {x : Fin n → ZMod p | ∀ i : Fin r, eval x (P i) = 0} := by
  have hcard : Fintype.card (ZMod p) = p ^ 1 := by rw [ZMod.card, pow_one]
  simpa only [one_mul] using
    prime_pow_dvd_ncard_common_zeros_of_pWeightDegree_le (ZMod p) hcard hW P w hw hwW

/-- **`p`-weight Hamming-weight divisibility:** over every finite field `F` of cardinality `p ^ f`,
if `pWeightDegree p P ≤ w` (`1 ≤ w`), then `p ^ ⌈f * (n - w) / w⌉` divides
`Set.ncard {x : Fin n → F | eval x P ≠ 0}`. -/
theorem prime_pow_dvd_ncard_eval_ne_zero_of_pWeightDegree_le (F : Type u) [Field F] [Fintype F]
    {p f n w : ℕ} [Fact p.Prime] (hcard : Fintype.card F = p ^ f) (hw1 : 1 ≤ w)
    (P : MvPolynomial (Fin n) F) (hw : pWeightDegree p P ≤ w) :
    p ^ ((f * (n - w) + w - 1) / w) ∣
      Set.ncard {x : Fin n → F | eval x P ≠ 0} := by
  classical
  have h0 := prime_pow_dvd_ncard_common_zeros_of_pWeightDegree_le F (r := 1) hcard hw1
    (fun _ => P) (fun _ => w) (fun _ => hw) (fun _ => le_rfl)
  have hset : {x : Fin n → F | ∀ _i : Fin 1, eval x P = 0} = {x : Fin n → F | eval x P = 0} := by
    ext x; simp
  rw [hset, sum_const, card_fin, smul_eq_mul, one_mul] at h0
  have hpart : Set.ncard {x : Fin n → F | eval x P = 0} +
      Set.ncard {x : Fin n → F | eval x P ≠ 0} = p ^ (f * n) := by
    have h := ncard_eval_zero_add_ne_zero F P
    rwa [hcard, ← pow_mul] at h
  have hexp_le : (f * (n - w) + w - 1) / w ≤ f * n := by
    refine (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < w)).mpr ?_
    have h1 : f * (n - w) ≤ f * n := Nat.mul_le_mul_left f (Nat.sub_le _ _)
    have h2 : f * n ≤ w * (f * n) := Nat.le_mul_of_pos_left _ hw1
    omega
  have hall_dvd : p ^ ((f * (n - w) + w - 1) / w) ∣ p ^ (f * n) := pow_dvd_pow p hexp_le
  rw [← hpart] at hall_dvd
  exact (Nat.dvd_add_right h0).mp hall_dvd

/-- **Unified Katz–Moreno–Moreno divisibility:** `p` raised to the maximum of the Katz `q`-power
exponent `f * ⌈(n - ∑ i, d i) / D⌉` and the Moreno–Moreno `p`-weight exponent
`⌈f * (n - ∑ i, w i) / W⌉` divides the common zero count in `Fⁿ`. -/
theorem prime_pow_max_dvd_ncard_common_zeros (F : Type u) [Field F] [Fintype F]
    {p f n r D W : ℕ} [Fact p.Prime] (hcard : Fintype.card F = p ^ f)
    (hD : 1 ≤ D) (hW : 1 ≤ W) (P : Fin r → MvPolynomial (Fin n) F) (d w : Fin r → ℕ)
    (hdeg : ∀ i : Fin r, (P i).totalDegree ≤ d i) (hdD : ∀ i : Fin r, d i ≤ D)
    (hw : ∀ i : Fin r, pWeightDegree p (P i) ≤ w i) (hwW : ∀ i : Fin r, w i ≤ W) :
    p ^ max (f * ((n - ∑ i : Fin r, d i + D - 1) / D))
        ((f * (n - ∑ i : Fin r, w i) + W - 1) / W) ∣
      Set.ncard {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} := by
  rcases max_choice (f * ((n - ∑ i : Fin r, d i + D - 1) / D))
      ((f * (n - ∑ i : Fin r, w i) + W - 1) / W) with hmax | hmax
  · rw [hmax, pow_mul, ← hcard]
    exact card_pow_dvd_ncard_common_zeros F hD P d hdeg hdD
  · rw [hmax]
    exact prime_pow_dvd_ncard_common_zeros_of_pWeightDegree_le F hcard hW P w hw hwW

/-! ### Unit-exact norm-sum extremals & bidirectional Katz vs. Moreno–Moreno separation -/

section NormSumExtremals

/-- Homogeneous degree-`s` finite-field norm polynomial over `K = GaloisField p f` (`1 ≤ f, s`),
whose evaluation at `0` vanishes uniquely and whose nonzero fibers all have exact size
`∑ m ∈ range s, (p ^ f) ^ m`. -/
private theorem exists_normPoly_galoisField (p f s : ℕ) [Fact p.Prime]
    (hf : 1 ≤ f) (hs : 1 ≤ s) :
    let K := GaloisField p f
    ∃ N_s : MvPolynomial (Fin s) K,
      N_s.totalDegree ≤ s ∧
      (∀ y : Fin s → K, eval y N_s = 0 ↔ y = 0) ∧
      (∀ a : K, a ≠ 0 →
        Set.ncard {y : Fin s → K | eval y N_s = a} =
          ∑ m ∈ range s, (p ^ f) ^ m) := by
  classical
  have hp : p.Prime := Fact.out
  let K := GaloisField p f
  let : Fintype K := Fintype.ofFinite K
  let L := GaloisField p (f * s)
  let : Fintype L := Fintype.ofFinite L
  have hf_ne : f ≠ 0 := by omega
  have hfs_ne : f * s ≠ 0 := Nat.mul_ne_zero hf_ne (by omega)
  have hcard_K : Fintype.card K = p ^ f := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p f hf_ne
  have hcard_L : Fintype.card L = (p ^ f) ^ s := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p (f * s) hfs_ne, pow_mul]
  have hdvd_fin : Module.finrank (ZMod p) K ∣ Module.finrank (ZMod p) L := by
    rw [GaloisField.finrank p hf_ne, GaloisField.finrank p hfs_ne]
    exact dvd_mul_right f s
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdvd_fin
  let : Algebra K L := φ.toRingHom.toAlgebra
  have hfin_KL : Module.finrank K L = s := by
    have hmul := Module.finrank_mul_finrank (ZMod p) K L
    rw [GaloisField.finrank p hf_ne, GaloisField.finrank p hfs_ne] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < f) hmul
  let b : Module.Basis (Fin s) K L := (Module.finBasis K L).reindex (finCongr hfin_KL)
  let mat : Matrix (Fin s) (Fin s) (MvPolynomial (Fin s) K) :=
    Matrix.of fun i j => ∑ k : Fin s, C (Algebra.leftMulMatrix b (b k) i j) * X k
  let N_s : MvPolynomial (Fin s) K := mat.det
  have hdeg : N_s.totalDegree ≤ s := by
    dsimp only [N_s]
    rw [Matrix.det_apply]
    refine MvPolynomial.totalDegree_finsetSum_le fun σ _ => ?_
    refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
    have h1 : (∏ i : Fin s, mat (σ i) i).totalDegree ≤ ∑ _i : Fin s, 1 := by
      refine (MvPolynomial.totalDegree_finsetProd univ _).trans (Finset.sum_le_sum fun i _ => ?_)
      dsimp only [mat, Matrix.of_apply]
      refine MvPolynomial.totalDegree_finsetSum_le fun k _ => ?_
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add])
    simpa using h1
  have heval_norm : ∀ y : Fin s → K, eval y N_s = Algebra.norm K (b.equivFun.symm y) := by
    intro y
    dsimp only [N_s]
    rw [RingHom.map_det (eval y) mat, Algebra.norm_eq_matrix_det b]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, mat, Matrix.of_apply, map_sum, map_mul,
      eval_C, eval_X, b.equivFun_symm_apply, map_smul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hzero_iff : ∀ y : Fin s → K, eval y N_s = 0 ↔ y = 0 := by
    intro y
    rw [heval_norm, Algebra.norm_eq_zero_iff, map_eq_zero_iff _ b.equivFun.symm.injective]
  have hsurj : Function.Surjective (Units.map (Algebra.norm K (S := L))) :=
    FiniteField.unitsMap_norm_surjective K L
  have hfiber_eq : ∀ a₁ a₂ : K, a₁ ≠ 0 → a₂ ≠ 0 →
      (univ.filter fun y : Fin s → K => eval y N_s = a₁).card =
        (univ.filter fun y : Fin s → K => eval y N_s = a₂).card := by
    intro a₁ a₂ ha₁ ha₂
    obtain ⟨u₁, hu₁⟩ := hsurj (Units.mk0 a₁ ha₁)
    obtain ⟨u₂, hu₂⟩ := hsurj (Units.mk0 a₂ ha₂)
    set g := u₂ * u₁⁻¹
    have hg_norm : Algebra.norm K (g : L) * a₁ = a₂ := by
      have hg_map :
          Units.map (Algebra.norm K (S := L)) g = Units.mk0 a₂ ha₂ * (Units.mk0 a₁ ha₁)⁻¹ := by
        rw [map_mul, map_inv, hu₂, hu₁]
      have hnorm_g : Algebra.norm K (g : L) = a₂ * a₁⁻¹ := by
        simpa only [Units.coe_map, MonoidHom.coe_ofClass, Units.val_mul, Units.val_inv_eq_inv_val,
          Units.val_mk0] using congrArg Units.val hg_map
      rw [hnorm_g, inv_mul_cancel_right₀ ha₁]
    refine Finset.card_bij (fun y _ => b.equivFun ((g : L) * b.equivFun.symm y)) ?_ ?_ ?_
    · intro y hy
      have hy' := (mem_filter.mp hy).right
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [heval_norm, LinearEquiv.symm_apply_apply, map_mul, ← heval_norm, hy', hg_norm]
    · intro y₁ _ y₂ _ h
      have h1 := b.equivFun.injective h
      have h2 := mul_left_cancel₀ (Units.ne_zero g) h1
      exact b.equivFun.symm.injective h2
    · intro z hz
      have hz' := (mem_filter.mp hz).right
      let y := b.equivFun ((g⁻¹ : Lˣ) * b.equivFun.symm z)
      refine ⟨y, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · rw [heval_norm, LinearEquiv.symm_apply_apply, map_mul, ← heval_norm, hz']
        have hginv : Algebra.norm K ((g⁻¹ : Lˣ) : L) * Algebra.norm K (g : L) = 1 := by
          rw [← map_mul, Units.inv_mul, map_one]
        calc Algebra.norm K ((g⁻¹ : Lˣ) : L) * a₂
            = Algebra.norm K ((g⁻¹ : Lˣ) : L) * (Algebra.norm K (g : L) * a₁) := by rw [← hg_norm]
          _ = (Algebra.norm K ((g⁻¹ : Lˣ) : L) * Algebra.norm K (g : L)) * a₁ := by ring
          _ = a₁ := by rw [hginv, one_mul]
      · dsimp only [y]
        rw [LinearEquiv.symm_apply_apply, ← mul_assoc, Units.mul_inv, one_mul,
          LinearEquiv.apply_symm_apply]
  refine ⟨N_s, hdeg, hzero_iff, fun a ha => ?_⟩
  have hncard_eq : Set.ncard {y : Fin s → K | eval y N_s = a} =
      (univ.filter fun y : Fin s → K => eval y N_s = a).card := by
    have hset : ({y : Fin s → K | eval y N_s = a} : Set (Fin s → K)) =
        ↑(univ.filter fun y : Fin s → K => eval y N_s = a) := by ext y; simp
    rw [hset, Set.ncard_coe_finset]
  rw [hncard_eq]
  have hpart_all : (∑ c : K, (univ.filter fun y : Fin s → K => eval y N_s = c).card) =
      (p ^ f) ^ s := by
    have h := Finset.card_eq_sum_card_image (eval · N_s) (univ : Finset (Fin s → K))
    have hsub : univ.image (fun y : Fin s → K => eval y N_s) ⊆ univ := subset_univ _
    have hsum_univ : (∑ c : K, (univ.filter fun y : Fin s → K => eval y N_s = c).card) =
        ∑ c ∈ univ.image (fun y : Fin s → K => eval y N_s),
          (univ.filter fun y : Fin s → K => eval y N_s = c).card := by
      refine (Finset.sum_subset hsub fun c _ hc => ?_).symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y _ hy
      exact hc (Finset.mem_image.mpr ⟨y, mem_univ y, hy⟩)
    rw [hsum_univ, ← h, Finset.card_univ, Fintype.card_fun, hcard_K, Fintype.card_fin]
  have h0_card : (univ.filter fun y : Fin s → K => eval y N_s = 0).card = 1 := by
    have heq : (univ.filter fun y : Fin s → K => eval y N_s = 0) = {0} := by
      ext y; simp [hzero_iff]
    rw [heq, card_singleton]
  have hsplit0 : (∑ c : K, (univ.filter fun y : Fin s → K => eval y N_s = c).card) =
      1 + (p ^ f - 1) * (univ.filter fun y : Fin s → K => eval y N_s = a).card := by
    rw [← Finset.add_sum_erase univ _ (mem_univ (0 : K)), h0_card]
    congr 1
    have hcongr : ∀ c ∈ (univ : Finset K).erase 0,
        (univ.filter fun y : Fin s → K => eval y N_s = c).card =
          (univ.filter fun y : Fin s → K => eval y N_s = a).card := fun c hc =>
      hfiber_eq c a (Finset.ne_of_mem_erase hc) ha
    rw [Finset.sum_congr rfl hcongr, sum_const, card_erase_of_mem (mem_univ _), card_univ,
      hcard_K, smul_eq_mul]
  rw [hsplit0] at hpart_all
  have hq2 : 2 ≤ p ^ f := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ p ^ 1 := Nat.pow_le_pow_left hp.two_le 1
      _ ≤ p ^ f := Nat.pow_le_pow_right hp.pos hf
  have hgeom : (p ^ f - 1) * ∑ m ∈ range s, (p ^ f) ^ m = (p ^ f) ^ s - 1 := by
    rw [mul_comm]; exact geom_sum_mul_of_one_le (by omega : 1 ≤ p ^ f) s
  have hqs_pos : 1 ≤ (p ^ f) ^ s := Nat.one_le_pow s (p ^ f) (by omega)
  have hmul_eq : (p ^ f - 1) * (univ.filter fun y : Fin s → K => eval y N_s = a).card =
      (p ^ f - 1) * ∑ m ∈ range s, (p ^ f) ^ m := by omega
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p ^ f - 1) hmul_eq

/-- Norm-sum recurrence on `t + 1` disjoint blocks of sizes `s₀, …, s_t ≥ 2`. -/
private theorem exists_normSum_exact_valuation_galoisField (p f : ℕ) [Fact p.Prime]
    (hf : 1 ≤ f) (L : List ℕ) (hL : L ≠ []) (hge2 : ∀ s ∈ L, 2 ≤ s) {B : ℕ}
    (hleB : ∀ s ∈ L, s ≤ B) :
    ∃ (G : MvPolynomial (Fin L.sum) (GaloisField p f)) (z u : ℕ),
      G.totalDegree ≤ B ∧
      (eval 0 G = 0) ∧
      Set.ncard {x : Fin L.sum → GaloisField p f | eval x G = 0} = z ∧
      (∀ a : GaloisField p f, a ≠ 0 →
        Set.ncard {x : Fin L.sum → GaloisField p f | eval x G = a} = u) ∧
      ((z : ℤ) - (u : ℤ) =
        ∏ j ∈ range L.length,
          (-((p ^ f : ℕ) : ℤ) * ∑ m ∈ range (L.getD j 0 - 1), ((p ^ f : ℕ) : ℤ) ^ m)) := by
  classical
  have hp : p.Prime := Fact.out
  let K := GaloisField p f
  let : Fintype K := Fintype.ofFinite K
  have hf_ne : f ≠ 0 := by omega
  have hcard_K : Fintype.card K = p ^ f := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p f hf_ne
  have hncard_fin : ∀ {m : ℕ} (P : MvPolynomial (Fin m) K) (c : K),
      Set.ncard {x : Fin m → K | eval x P = c} =
        (univ.filter fun x : Fin m → K => eval x P = c).card := fun P c => by
    have hs : ({x : _ | eval x P = c} : Set _) = ↑(univ.filter fun x => eval x P = c) := by
      ext x; simp
    rw [hs, Set.ncard_coe_finset]
  set q := p ^ f
  revert hL hge2 hleB
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons s L' ih =>
    intro _ hge2 hleB
    have hs2 : 2 ≤ s := hge2 s List.mem_cons_self
    have hsB : s ≤ B := hleB s List.mem_cons_self
    obtain ⟨N_s, hNs_deg, hNs_zero, hNs_fiber_nc⟩ :=
      exists_normPoly_galoisField p f s hf (by omega)
    have hNs_fiber : ∀ a : K, a ≠ 0 →
        (univ.filter fun y : Fin s → K => eval y N_s = a).card = ∑ m ∈ range s, q ^ m :=
      fun a ha => (hncard_fin N_s a).symm.trans (hNs_fiber_nc a ha)
    by_cases hL'_nil : L' = []
    · subst hL'_nil
      simp only [List.length_singleton, range_one, prod_singleton, List.getD_cons_zero]
      refine ⟨N_s, 1, ∑ m ∈ range s, q ^ m, hNs_deg.trans hsB, (hNs_zero 0).mpr rfl,
        (hncard_fin N_s 0).trans ?_, hNs_fiber_nc, ?_⟩
      · have heq : (univ.filter fun x : Fin s → K => eval x N_s = 0) = {0} := by
          ext x; simp [hNs_zero]
        rw [heq, card_singleton]
      · have hsplit : (∑ m ∈ range s, (q : ℤ) ^ m) =
            1 + (q : ℤ) * ∑ m ∈ range (s - 1), (q : ℤ) ^ m := by
          conv_lhs => rw [show s = (s - 1) + 1 by omega, Finset.sum_range_succ']
          rw [pow_zero, Finset.mul_sum]
          have h1 : (∑ x ∈ range (s - 1), (q : ℤ) ^ (x + 1)) =
              ∑ x ∈ range (s - 1), (q : ℤ) * (q : ℤ) ^ x :=
            Finset.sum_congr rfl fun x _ => by rw [pow_succ']
          rw [h1]; ring
        push_cast
        linarith
    · obtain ⟨G', z', u', hG'_deg, hG'_0, hz'_nc, hu'_nc, hdiff'⟩ :=
        ih hL'_nil (fun x hx => hge2 x (List.mem_cons_of_mem s hx))
          (fun x hx => hleB x (List.mem_cons_of_mem s hx))
      have hz'_card : (univ.filter fun x : Fin L'.sum → K => eval x G' = 0).card = z' :=
        (hncard_fin G' 0).symm.trans hz'_nc
      have hu'_card : ∀ a : K, a ≠ 0 →
          (univ.filter fun x : Fin L'.sum → K => eval x G' = a).card = u' :=
        fun a ha => (hncard_fin G' a).symm.trans (hu'_nc a ha)
      let G : MvPolynomial (Fin (s + L'.sum)) K :=
        MvPolynomial.rename (Fin.castAdd L'.sum) N_s +
          MvPolynomial.rename (Fin.natAdd s) G'
      have hG_deg : G.totalDegree ≤ B :=
        (MvPolynomial.totalDegree_add _ _).trans
          (Nat.max_le.mpr
            ⟨(MvPolynomial.totalDegree_rename_le _ _).trans (hNs_deg.trans hsB),
             (MvPolynomial.totalDegree_rename_le _ _).trans hG'_deg⟩)
      have hG_0 : eval 0 G = 0 := by
        dsimp only [G]
        rw [eval_add, MvPolynomial.eval_rename, MvPolynomial.eval_rename]
        have hc0 : (0 : Fin (s + L'.sum) → K) ∘ Fin.castAdd L'.sum = 0 := rfl
        have hn0 : (0 : Fin (s + L'.sum) → K) ∘ Fin.natAdd s = 0 := rfl
        rw [hc0, hn0, (hNs_zero 0).mpr rfl, hG'_0, add_zero]
      set u_s := ∑ m ∈ range s, q ^ m
      have hfiber_G : ∀ c : K,
          ((univ.filter fun x : Fin (s + L'.sum) → K => eval x G = c).card : ℤ) =
            (u_s : ℤ) * (q : ℤ) ^ L'.sum +
              (1 - (u_s : ℤ)) *
                ((univ.filter fun v : Fin L'.sum → K => eval v G' = c).card : ℤ) := by
        intro c
        let splitEq : (Fin (s + L'.sum) → K) ≃ (Fin s → K) × (Fin L'.sum → K) :=
          { toFun := fun x => (x ∘ Fin.castAdd L'.sum, x ∘ Fin.natAdd s)
            invFun := fun uv => Fin.addCases uv.fst uv.snd
            left_inv := fun x => by
              funext i
              by_cases hi : i.val < s
              · let j : Fin s := ⟨i.val, hi⟩
                have h : i = Fin.castAdd L'.sum j := by ext; rfl
                rw [h]; simp
              · let j : Fin L'.sum := ⟨i.val - s, by omega⟩
                have h : i = Fin.natAdd s j := by ext; dsimp [j]; omega
                rw [h]; simp
            right_inv := fun ⟨u, v⟩ => by
              ext j <;> simp }
        have hcard_prod :
            (univ.filter fun x : Fin (s + L'.sum) → K => eval x G = c).card =
              (univ.filter fun uv : (Fin s → K) × (Fin L'.sum → K) =>
                eval uv.fst N_s + eval uv.snd G' = c).card := by
          refine Finset.card_bij (fun x _ => splitEq x) ?_ ?_ ?_
          · intro x hx
            have hx' := (mem_filter.mp hx).right
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            dsimp only [G] at hx'
            rwa [eval_add, MvPolynomial.eval_rename, MvPolynomial.eval_rename] at hx'
          · intro x₁ _ x₂ _ h; exact splitEq.injective h
          · intro uv huv
            have huv' := (mem_filter.mp huv).right
            refine ⟨splitEq.symm uv, mem_filter.mpr ⟨mem_univ _, ?_⟩,
              splitEq.apply_symm_apply uv⟩
            dsimp only [G]
            rw [eval_add, MvPolynomial.eval_rename, MvPolynomial.eval_rename]
            have h1 := congrArg Prod.fst (splitEq.apply_symm_apply uv)
            have h2 := congrArg Prod.snd (splitEq.apply_symm_apply uv)
            change splitEq.symm uv ∘ Fin.castAdd L'.sum = uv.fst at h1
            change splitEq.symm uv ∘ Fin.natAdd s = uv.snd at h2
            rwa [h1, h2]
        have hprod_sum :
            (univ.filter fun uv : (Fin s → K) × (Fin L'.sum → K) =>
              eval uv.fst N_s + eval uv.snd G' = c).card =
            ∑ v : Fin L'.sum → K,
              (univ.filter fun u : Fin s → K => eval u N_s = c - eval v G').card := by
          have hbij_sig :
              (univ.filter fun uv : (Fin s → K) × (Fin L'.sum → K) =>
                eval uv.fst N_s + eval uv.snd G' = c).card =
              ((univ : Finset (Fin L'.sum → K)).sigma fun v =>
                univ.filter fun u : Fin s → K => eval u N_s = c - eval v G').card := by
            refine Finset.card_bij (fun uv _ => ⟨uv.snd, uv.fst⟩) ?_ ?_ ?_
            · intro uv huv
              have huv' := (mem_filter.mp huv).right
              exact mem_sigma.mpr
                ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, eq_sub_of_add_eq huv'⟩⟩
            · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
              simp only [Sigma.mk.injEq] at h
              exact Prod.ext (eq_of_heq h.right) h.left
            · rintro ⟨v, u⟩ hvu
              obtain ⟨_, hvu_r⟩ := mem_sigma.mp hvu
              have hu' := (mem_filter.mp hvu_r).right
              exact ⟨(u, v), mem_filter.mpr ⟨mem_univ _, by linear_combination hu'⟩, rfl⟩
          rw [hbij_sig, Finset.card_sigma]
        rw [hcard_prod, hprod_sum]
        set S_eq := univ.filter fun v : Fin L'.sum → K => eval v G' = c
        set S_ne := univ.filter fun v : Fin L'.sum → K => eval v G' ≠ c
        have hpart_V : S_eq.card + S_ne.card = q ^ L'.sum := by
          have h := Finset.card_filter_add_card_filter_not
            (s := (univ : Finset (Fin L'.sum → K))) (fun v => eval v G' = c)
          rwa [Finset.card_univ, Fintype.card_fun, hcard_K, Fintype.card_fin] at h
        have hsum_split :
            (∑ v : Fin L'.sum → K,
              (univ.filter fun u : Fin s → K => eval u N_s = c - eval v G').card) =
            S_eq.card * 1 + S_ne.card * u_s := by
          have hdisj : Disjoint S_eq S_ne := by
            rw [Finset.disjoint_left]
            intro v h1 h2
            exact (mem_filter.mp h2).right (mem_filter.mp h1).right
          have hunion : S_eq ∪ S_ne = univ := by
            ext v
            simp only [S_eq, S_ne, mem_union, mem_filter, mem_univ, true_and, iff_true]
            exact em _
          rw [← hunion, Finset.sum_union hdisj]
          congr 1
          · have h1 : ∀ v ∈ S_eq,
                (univ.filter fun u : Fin s → K => eval u N_s = c - eval v G').card = 1 := by
              intro v hv
              rw [(mem_filter.mp hv).right, sub_self]
              have heq : (univ.filter fun u : Fin s → K => eval u N_s = 0) = {0} := by
                ext u; simp [hNs_zero]
              rw [heq, card_singleton]
            rw [Finset.sum_congr rfl h1, sum_const, smul_eq_mul]
          · have h2 : ∀ v ∈ S_ne,
                (univ.filter fun u : Fin s → K => eval u N_s = c - eval v G').card = u_s := by
              intro v hv
              exact hNs_fiber _ (sub_ne_zero.mpr (Ne.symm (mem_filter.mp hv).right))
            rw [Finset.sum_congr rfl h2, sum_const, smul_eq_mul]
        rw [hsum_split]
        have hSne_z : (S_ne.card : ℤ) = (q : ℤ) ^ L'.sum - (S_eq.card : ℤ) := by
          have : (S_eq.card : ℤ) + (S_ne.card : ℤ) = (q : ℤ) ^ L'.sum := by exact_mod_cast hpart_V
          linarith
        push_cast
        rw [hSne_z]
        ring
      set z := (univ.filter fun x : Fin (s + L'.sum) → K => eval x G = 0).card
      set u := (univ.filter fun x : Fin (s + L'.sum) → K => eval x G = 1).card
      refine ⟨G, z, u, hG_deg, hG_0, hncard_fin G 0, fun a ha => (hncard_fin G a).trans ?_, ?_⟩
      · have h1 := hfiber_G a
        have h2 := hfiber_G 1
        rw [hu'_card a ha] at h1
        rw [hu'_card 1 one_ne_zero] at h2
        exact Int.ofNat_inj.mp (h1.trans h2.symm)
      · have hz_eq := hfiber_G 0
        have hu_eq := hfiber_G 1
        rw [hz'_card] at hz_eq
        rw [hu'_card 1 one_ne_zero] at hu_eq
        change (z : ℤ) = _ at hz_eq
        change (u : ℤ) = _ at hu_eq
        have h1_sub_us : (1 : ℤ) - (u_s : ℤ) =
            -(q : ℤ) * ∑ m ∈ range (s - 1), (q : ℤ) ^ m := by
          dsimp only [u_s]
          conv_lhs => rw [show s = (s - 1) + 1 by omega, Finset.sum_range_succ']
          push_cast
          have hpow1 : (∑ x ∈ range (s - 1), (q : ℤ) ^ (x + 1)) =
              (q : ℤ) * ∑ x ∈ range (s - 1), (q : ℤ) ^ x := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => pow_succ' (q : ℤ) x
          rw [pow_zero, hpow1]
          ring
        have hdiff_cur : (z : ℤ) - (u : ℤ) =
            (-(q : ℤ) * ∑ m ∈ range (s - 1), (q : ℤ) ^ m) * ((z' : ℤ) - (u' : ℤ)) := by
          rw [hz_eq, hu_eq, ← h1_sub_us]; ring
        rw [hdiff_cur, hdiff', List.length_cons, Finset.prod_range_succ', List.getD_cons_zero]
        have hshift : (∏ k ∈ range L'.length,
            -(q : ℤ) * ∑ m ∈ range ((s :: L').getD (k + 1) 0 - 1), (q : ℤ) ^ m) =
            ∏ j ∈ range L'.length,
              -(q : ℤ) * ∑ m ∈ range (L'.getD j 0 - 1), (q : ℤ) ^ m :=
          Finset.prod_congr rfl fun k _ => by simp
        rw [hshift, mul_comm]

/-- Extract exact `q`-adic valuation `t = L.length - 1` when `t + 2 ≤ S`. -/
private theorem exact_q_valuation_of_normSum_diff {q S t z u : ℕ} {A_odd : ℤ} (hq : 2 ≤ q)
    (hpart : z + (q - 1) * u = q ^ S)
    (hS : t + 2 ≤ S)
    (hdiff : (z : ℤ) - (u : ℤ) = (-(q : ℤ)) ^ (t + 1) * A_odd)
    (hcop : (q : ℤ) ∣ A_odd - 1) :
    q ^ t ∣ z ∧ ¬ q ^ (t + 1) ∣ z := by
  have hp_z : (z : ℤ) + ((q : ℤ) - 1) * (u : ℤ) = (q : ℤ) ^ S := by
    have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Int.ofNat_sub (by omega)
    have := congrArg (Nat.cast (R := ℤ)) hpart
    push_cast at this
    rwa [hq1] at this
  have hqz' : (q : ℤ) * (z : ℤ) =
      (q : ℤ) ^ S + ((q : ℤ) - 1) * ((-(q : ℤ)) ^ (t + 1) * A_odd) := by
    calc (q : ℤ) * (z : ℤ)
        = ((z : ℤ) + ((q : ℤ) - 1) * (u : ℤ)) + ((q : ℤ) - 1) * ((z : ℤ) - (u : ℤ)) := by ring
      _ = (q : ℤ) ^ S + ((q : ℤ) - 1) * ((-(q : ℤ)) ^ (t + 1) * A_odd) := by rw [hp_z, hdiff]
  have hneg_pow : (-(q : ℤ)) ^ (t + 1) = (q : ℤ) * ((q : ℤ) ^ t * (-1 : ℤ) ^ (t + 1)) := by
    rw [neg_eq_neg_one_mul (q : ℤ), mul_pow, pow_succ (q : ℤ) t]
    ring
  have hS_split : (q : ℤ) ^ S = (q : ℤ) * ((q : ℤ) ^ t * (q : ℤ) ^ (S - (t + 1))) := by
    conv_lhs => rw [show S = 1 + t + (S - (t + 1)) by omega, pow_add, pow_add, pow_one]
    ring
  set Q_quo : ℤ := (q : ℤ) ^ (S - (t + 1)) + ((q : ℤ) - 1) * (-1 : ℤ) ^ (t + 1) * A_odd
  have hz_closed : (z : ℤ) = (q : ℤ) ^ t * Q_quo := by
    apply mul_left_cancel₀ (by positivity : (q : ℤ) ≠ 0)
    dsimp only [Q_quo]
    rw [hqz', hS_split, hneg_pow]
    ring
  have hqt_dvd : q ^ t ∣ z := by
    refine Int.ofNat_dvd.mp ⟨Q_quo, ?_⟩
    push_cast
    exact hz_closed
  refine ⟨hqt_dvd, fun hqt1 => ?_⟩
  have hqt1_z : ((q ^ (t + 1) : ℕ) : ℤ) ∣ (z : ℤ) := Int.ofNat_dvd.mpr hqt1
  obtain ⟨k, hk⟩ := hqt1_z
  rw [Nat.cast_pow, pow_succ, mul_assoc] at hk
  have hQ_eq : Q_quo = (q : ℤ) * k :=
    mul_left_cancel₀ (pow_ne_zero t (by positivity : (q : ℤ) ≠ 0)) (hz_closed.symm.trans hk)
  obtain ⟨cA, hcA⟩ := hcop
  have hpow_dvd : (q : ℤ) ∣ (q : ℤ) ^ (S - (t + 1)) :=
    dvd_pow_self (q : ℤ) (by omega : S - (t + 1) ≠ 0)
  obtain ⟨cP, hcP⟩ := hpow_dvd
  -- `Q_quo ≡ -(-1)^(t+1) (mod q)`, so `(q : ℤ) ∣ (-1)^(t+1)`, impossible since `q ≥ 2`!
  have hunit_dvd : (q : ℤ) ∣ (-1 : ℤ) ^ (t + 1) := by
    refine ⟨cP + (-1 : ℤ) ^ (t + 1) * (A_odd - cA) - k, ?_⟩
    have hA_eq : A_odd = (q : ℤ) * cA + 1 := eq_add_of_sub_eq hcA
    have : Q_quo - (q : ℤ) * k = 0 := sub_eq_zero.mpr hQ_eq
    dsimp only [Q_quo] at this
    rw [hcP, hA_eq] at this
    rw [hA_eq]
    linear_combination -this
  have h1_dvd : (q : ℤ) ∣ 1 := by
    have hsq : (-1 : ℤ) ^ (t + 1) * (-1 : ℤ) ^ (t + 1) = 1 := by
      rw [← pow_add, show t + 1 + (t + 1) = 2 * (t + 1) by ring, pow_mul]
      norm_num
    rw [← hsq]
    exact dvd_mul_of_dvd_left hunit_dvd _
  have hle1 : q ≤ 1 := Int.le_of_ofNat_le_ofNat (Int.le_of_dvd zero_lt_one h1_dvd)
  omega

/-- When `n ≤ ∑ i, d i`, pack disjoint finite-field norm forms so `{x | ∀ i, P i x = 0} = {0}`. -/
private theorem exists_unique_common_zero_of_le_sum (p f : ℕ) [Fact p.Prime] (hf : 1 ≤ f) :
    ∀ (r n : ℕ) (d : Fin r → ℕ), n ≤ ∑ i : Fin r, d i →
      ∃ P : Fin r → MvPolynomial (Fin n) (GaloisField p f),
        (∀ i : Fin r, (P i).totalDegree ≤ d i) ∧
        (∀ x : Fin n → GaloisField p f, (∀ i : Fin r, eval x (P i) = 0) ↔ x = 0) := by
  let K := GaloisField p f
  intro r
  induction r with
  | zero =>
    intro n d hn
    simp only [univ_eq_empty, sum_empty, Nat.le_zero] at hn
    subst hn
    exact ⟨Fin.elim0, fun i => Fin.elim0 i,
      fun x => ⟨fun _ => Subsingleton.elim x 0, fun _ i => Fin.elim0 i⟩⟩
  | succ r ih =>
    intro n d hn
    rw [Fin.sum_univ_succ] at hn
    let s₀ := min n (d 0)
    let n' := n - s₀
    have hs₀_le : s₀ ≤ d 0 := Nat.min_le_right _ _
    have hn_eq : s₀ + n' = n := by omega
    have hn'_le : n' ≤ ∑ j : Fin r, d j.succ := by omega
    obtain ⟨P₀, hP₀_deg, hP₀_zero⟩ :
        ∃ P₀ : MvPolynomial (Fin s₀) K,
          P₀.totalDegree ≤ d 0 ∧ (∀ y : Fin s₀ → K, eval y P₀ = 0 ↔ y = 0) := by
      by_cases hs₀0 : s₀ = 0
      · have : Subsingleton (Fin s₀ → K) := by rw [hs₀0]; infer_instance
        exact ⟨0, by simp, fun y => ⟨fun _ => Subsingleton.elim y 0, fun _ => map_zero _⟩⟩
      · obtain ⟨N_s, hN_deg, hN_zero, _⟩ :=
          exists_normPoly_galoisField p f s₀ hf (by omega)
        exact ⟨N_s, hN_deg.trans hs₀_le, hN_zero⟩
    obtain ⟨P', hP'_deg, hP'_zero⟩ := ih n' (fun j => d j.succ) hn'_le
    let Q : Fin (r + 1) → MvPolynomial (Fin (s₀ + n')) K :=
      Fin.cases (MvPolynomial.rename (Fin.castAdd n') P₀)
        (fun j => MvPolynomial.rename (Fin.natAdd s₀) (P' j))
    let P : Fin (r + 1) → MvPolynomial (Fin n) K :=
      fun i => MvPolynomial.rename (finCongr hn_eq) (Q i)
    refine ⟨P, fun i => ?_, fun x => ?_⟩
    · refine (MvPolynomial.totalDegree_rename_le _ _).trans ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · exact (MvPolynomial.totalDegree_rename_le _ _).trans hP₀_deg
      · exact (MvPolynomial.totalDegree_rename_le _ _).trans (hP'_deg j)
    · constructor
      · intro hall
        have h0 := hall 0
        dsimp only [P, Q] at h0
        rw [Fin.cases_zero, MvPolynomial.eval_rename, MvPolynomial.eval_rename, hP₀_zero] at h0
        have hsucc : ∀ j : Fin r, eval ((x ∘ finCongr hn_eq) ∘ Fin.natAdd s₀) (P' j) = 0 := by
          intro j
          have hj := hall j.succ
          dsimp only [P, Q] at hj
          rwa [Fin.cases_succ, MvPolynomial.eval_rename, MvPolynomial.eval_rename] at hj
        have h1 := (hP'_zero _).mp hsucc
        funext v
        let v' : Fin (s₀ + n') := (finCongr hn_eq).symm v
        have hv_eq : finCongr hn_eq v' = v := Equiv.apply_symm_apply _ v
        by_cases hlt : v'.val < s₀
        · have hc := congrFun h0 ⟨v'.val, hlt⟩
          dsimp only [Function.comp_apply, Pi.zero_apply] at hc
          have hcast : Fin.castAdd n' ⟨v'.val, hlt⟩ = v' := by ext; rfl
          rw [hcast, hv_eq] at hc
          exact hc
        · have hc := congrFun h1 ⟨v'.val - s₀, by omega⟩
          dsimp only [Function.comp_apply, Pi.zero_apply] at hc
          have hnat : Fin.natAdd s₀ ⟨v'.val - s₀, by omega⟩ = v' := by ext; dsimp; omega
          rw [hnat, hv_eq] at hc
          exact hc
      · rintro rfl i
        dsimp only [P, Q]
        rw [MvPolynomial.eval_rename]
        have hcomp0 : (0 : Fin n → K) ∘ finCongr hn_eq = 0 := rfl
        rw [hcomp0]
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [Fin.cases_zero, MvPolynomial.eval_rename]
          exact (hP₀_zero 0).mpr rfl
        · rw [Fin.cases_succ, MvPolynomial.eval_rename]
          exact (hP'_zero 0).mpr rfl j

/-- Extract exact `q`-adic valuation `L.length - 1` from
`exists_normSum_exact_valuation_galoisField` whenever `L.length + 1 ≤ L.sum`. -/
private theorem exists_normSum_exact_q_dvd_galoisField (p f : ℕ) [Fact p.Prime] (hf : 1 ≤ f)
    (L : List ℕ) (hL : L ≠ []) (hge2 : ∀ s ∈ L, 2 ≤ s) {B : ℕ} (hleB : ∀ s ∈ L, s ≤ B)
    (hS : L.length + 1 ≤ L.sum) :
    ∃ G : MvPolynomial (Fin L.sum) (GaloisField p f),
      G.totalDegree ≤ B ∧
      1 ≤ Set.ncard {x : Fin L.sum → GaloisField p f | eval x G = 0} ∧
      (p ^ f) ^ (L.length - 1) ∣
        Set.ncard {x : Fin L.sum → GaloisField p f | eval x G = 0} ∧
      ¬ (p ^ f) ^ L.length ∣
        Set.ncard {x : Fin L.sum → GaloisField p f | eval x G = 0} := by
  classical
  have hp : p.Prime := Fact.out
  let K := GaloisField p f
  let : Fintype K := Fintype.ofFinite K
  have hf_ne : f ≠ 0 := by omega
  have hcard_K : Fintype.card K = p ^ f := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p f hf_ne
  set q := p ^ f
  have hq2 : 2 ≤ q := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ p ^ 1 := Nat.pow_le_pow_left hp.two_le 1
      _ ≤ p ^ f := Nat.pow_le_pow_right hp.pos hf
  obtain ⟨G, z, u, hG_deg, hG_0, hz_nc, hu_nc, hdiff⟩ :=
    exists_normSum_exact_valuation_galoisField p f hf L hL hge2 hleB
  have hlen_pos : 1 ≤ L.length := List.length_pos_iff.mpr hL
  set t := L.length - 1
  have ht1 : t + 1 = L.length := by omega
  have hncard_fin : ∀ c : K,
      Set.ncard {x : Fin L.sum → K | eval x G = c} =
        (univ.filter fun x : Fin L.sum → K => eval x G = c).card := fun c => by
    have hs : ({x : _ | eval x G = c} : Set _) = ↑(univ.filter fun x => eval x G = c) := by
      ext x; simp
    rw [hs, Set.ncard_coe_finset]
  have hz_pos : 1 ≤ z := by
    rw [← hz_nc, hncard_fin]
    exact Finset.card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, hG_0⟩⟩
  have hpart : z + (q - 1) * u = q ^ L.sum := by
    have htotal : (∑ c : K, (univ.filter fun x : Fin L.sum → K => eval x G = c).card) =
        q ^ L.sum := by
      have h1 := Finset.card_eq_sum_card_fiberwise
        (s := (univ : Finset (Fin L.sum → K))) (t := (univ : Finset K))
        (f := fun x => eval x G) (fun _ _ => mem_univ _)
      rw [Finset.card_univ, Fintype.card_fun, hcard_K, Fintype.card_fin] at h1
      exact h1.symm
    rw [← Finset.add_sum_erase univ _ (mem_univ (0 : K))] at htotal
    have h0_eq : (univ.filter fun x : Fin L.sum → K => eval x G = 0).card = z :=
      (hncard_fin 0).symm.trans hz_nc
    have hrest : (∑ c ∈ (univ : Finset K).erase 0,
        (univ.filter fun x : Fin L.sum → K => eval x G = c).card) = (q - 1) * u := by
      have hc : ∀ c ∈ (univ : Finset K).erase 0,
          (univ.filter fun x : Fin L.sum → K => eval x G = c).card = u := fun c hc =>
        (hncard_fin c).symm.trans (hu_nc c (Finset.ne_of_mem_erase hc))
      rw [Finset.sum_congr rfl hc, sum_const, card_erase_of_mem (mem_univ _), card_univ, hcard_K,
        smul_eq_mul]
    rw [h0_eq, hrest] at htotal
    exact htotal
  let f_odd (j : ℕ) : ℤ := ∑ m ∈ range (L.getD j 0 - 1), (q : ℤ) ^ m
  set A_odd : ℤ := ∏ j ∈ range L.length, f_odd j
  have hdiff_fact : (z : ℤ) - (u : ℤ) = (-(q : ℤ)) ^ (t + 1) * A_odd := by
    rw [hdiff, ht1, Finset.prod_mul_distrib, prod_const, card_range]
  have hcop : (q : ℤ) ∣ A_odd - 1 := by
    refine prod_sub_one_dvd (range L.length) (q : ℤ) f_odd fun j hj => ?_
    have hj_lt : j < L.length := mem_range.mp hj
    have hmem_L : L.getD j 0 ∈ L := by
      rw [List.getD_eq_getElem _ _ hj_lt]
      exact List.getElem_mem hj_lt
    have hs2 : 2 ≤ L.getD j 0 := hge2 _ hmem_L
    dsimp only [f_odd]
    rw [show L.getD j 0 - 1 = (L.getD j 0 - 2) + 1 by omega, Finset.sum_range_succ', pow_zero]
    have hmul : (∑ x ∈ range (L.getD j 0 - 2), (q : ℤ) ^ (x + 1)) =
        (q : ℤ) * ∑ x ∈ range (L.getD j 0 - 2), (q : ℤ) ^ x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => pow_succ' (q : ℤ) x
    rw [hmul]
    exact ⟨∑ x ∈ range (L.getD j 0 - 2), (q : ℤ) ^ x, by ring⟩
  obtain ⟨hdvd_t, hndvd_t1⟩ :=
    exact_q_valuation_of_normSum_diff hq2 hpart (by omega : t + 2 ≤ L.sum) hdiff_fact hcop
  rw [ht1] at hndvd_t1
  refine ⟨G, hG_deg, ?_⟩
  rw [hz_nc]
  exact ⟨hz_pos, hdvd_t, hndvd_t1⟩

end NormSumExtremals

/-- **Unit-exact optimality of Katz's theorem (1971) and Ax's theorem (1964):** for every finite
field `F`, every `n : ℕ`, every `r ≥ 1`, and every positive degree tuple `d : Fin r → ℕ`, there
exists an explicit norm-sum system `P` with `(P i).totalDegree ≤ d i`, nonempty zero set, and
exact `q`-adic valuation `μ = (n - ∑ i, d i + D - 1) / D` (`q ^ μ ∣ #Z`, `¬ q ^ (μ + 1) ∣ #Z`). -/
theorem exists_common_zeros_exact_katz_valuation (F : Type u) [Field F] [Fintype F]
    (n r : ℕ) (hr : 1 ≤ r) (d : Fin r → ℕ) (hd : ∀ i : Fin r, 1 ≤ d i) :
    let D := univ.sup d
    let μ := (n - ∑ i : Fin r, d i + D - 1) / D
    ∃ P : Fin r → MvPolynomial (Fin n) F,
      (∀ i : Fin r, (P i).totalDegree ≤ d i) ∧
      1 ≤ Set.ncard {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} ∧
      Fintype.card F ^ μ ∣ Set.ncard {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} ∧
      ¬ Fintype.card F ^ (μ + 1) ∣ Set.ncard {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} := by
  classical
  dsimp only
  obtain ⟨p, _⟩ := CharP.exists F
  obtain ⟨f_pn, hp, hcard⟩ := FiniteField.card F p
  set f : ℕ := (f_pn : ℕ)
  have hf : 1 ≤ f := f_pn.pos
  have : Fact p.Prime := ⟨hp⟩
  let : Algebra (ZMod p) F := ZMod.algebra F p
  let K := GaloisField p f
  let : Fintype K := Fintype.ofFinite K
  let e : F ≃+* K := (GaloisField.algEquivGaloisFieldOfFintype p f hcard).toRingEquiv
  have hcard_K : Fintype.card K = p ^ f := (Fintype.card_congr e.toEquiv).symm.trans hcard
  set q := p ^ f
  have hq2 : 2 ≤ q := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ p ^ 1 := Nat.pow_le_pow_left hp.two_le 1
      _ ≤ p ^ f := Nat.pow_le_pow_right hp.pos hf
  set D := univ.sup d
  set S_d := ∑ i : Fin r, d i
  set μ := (n - S_d + D - 1) / D
  let i₀ : Fin r := ⟨0, hr⟩
  have hD_ge1 : 1 ≤ D := (hd i₀).trans (Finset.le_sup (f := d) (mem_univ i₀))
  suffices hK : ∃ P_K : Fin r → MvPolynomial (Fin n) K,
      (∀ i : Fin r, (P_K i).totalDegree ≤ d i) ∧
      1 ≤ Set.ncard {x : Fin n → K | ∀ i : Fin r, eval x (P_K i) = 0} ∧
      q ^ μ ∣ Set.ncard {x : Fin n → K | ∀ i : Fin r, eval x (P_K i) = 0} ∧
      ¬ q ^ (μ + 1) ∣ Set.ncard {x : Fin n → K | ∀ i : Fin r, eval x (P_K i) = 0} by
    obtain ⟨P_K, hdeg_K, h1, hdvd, hndvd⟩ := hK
    refine ⟨fun i => (P_K i).map e.symm.toRingHom,
      fun i => (totalDegree_map_ringEquiv e.symm (P_K i)).le.trans (hdeg_K i), ?_⟩
    dsimp only
    rw [← common_zeros_congr_ringEquiv e.symm P_K, hcard]
    exact ⟨h1, hdvd, hndvd⟩
  rcases le_or_gt n S_d with hn_le | hn_gt
  · -- Case 1: `n ≤ ∑ i, d i`, so `μ = 0` and `#Z = 1`.
    have hμ0 : μ = 0 := by
      dsimp only [μ]
      rw [Nat.sub_eq_zero_of_le hn_le, zero_add]
      exact Nat.div_eq_of_lt (by omega)
    obtain ⟨P_K, hdeg_K, hzero_K⟩ := exists_unique_common_zero_of_le_sum p f hf r n d hn_le
    have hncard1 : Set.ncard {x : Fin n → K | ∀ i : Fin r, eval x (P_K i) = 0} = 1 := by
      have hset : ({x : Fin n → K | ∀ i : Fin r, eval x (P_K i) = 0} : Set _) = {0} := by
        ext x; simp [hzero_K]
      rw [hset, Set.ncard_singleton]
    refine ⟨P_K, hdeg_K, ?_⟩
    rw [hncard1, hμ0]
    refine ⟨le_rfl, by simp, fun hdvd1 => ?_⟩
    rw [zero_add, pow_one] at hdvd1
    have := Nat.le_of_dvd zero_lt_one hdvd1
    omega
  · -- `S_d < n`: split on `D = 1` vs `2 ≤ D`.
    by_cases hD1 : D = 1
    · -- Case 2: `D = 1`, so every `d i = 1`, `S_d = r < n`, `μ = n - r`, and `P i = X i`.
      have hd_eq1 : ∀ i : Fin r, d i = 1 := fun i =>
        le_antisymm ((Finset.le_sup (f := d) (mem_univ i)).trans hD1.le) (hd i)
      have hSd_eq : S_d = r := by
        dsimp only [S_d]
        rw [Finset.sum_congr rfl fun i _ => hd_eq1 i, sum_const, card_fin, smul_eq_mul, mul_one]
      have hμ_eq : μ = n - r := by
        dsimp only [μ]; rw [hSd_eq, hD1]; omega
      let P_K : Fin r → MvPolynomial (Fin n) K := fun i => X ⟨i.val, by omega⟩
      have hdeg_K : ∀ i : Fin r, (P_K i).totalDegree ≤ d i := fun i => by
        dsimp only [P_K]
        rw [hd_eq1 i, MvPolynomial.totalDegree_X]
      have hncard_eq : Set.ncard {x : Fin n → K | ∀ i : Fin r, eval x (P_K i) = 0} =
          q ^ (n - r) := by
        let sZ := univ.filter fun x : Fin n → K => ∀ i : Fin r, eval x (P_K i) = 0
        have hsZ : ({x : Fin n → K | ∀ i : Fin r, eval x (P_K i) = 0} : Set _) = ↑sZ := by
          ext x; simp [sZ]
        rw [hsZ, Set.ncard_coe_finset]
        have hbij : sZ.card = (univ : Finset (Fin (n - r) → K)).card := by
          refine Finset.card_bij (fun x _ j => x ⟨r + j.val, by omega⟩) ?_ ?_ ?_
          · intro _ _; exact mem_univ _
          · intro x₁ hx₁ x₂ hx₂ h
            have h0₁ := (mem_filter.mp hx₁).right
            have h0₂ := (mem_filter.mp hx₂).right
            funext v
            by_cases hv : v.val < r
            · have e₁ := h0₁ ⟨v.val, hv⟩
              have e₂ := h0₂ ⟨v.val, hv⟩
              dsimp only [P_K] at e₁ e₂
              rw [eval_X] at e₁ e₂
              exact e₁.trans e₂.symm
            · have hj := congrFun h ⟨v.val - r, by omega⟩
              simpa [show r + (v.val - r) = v.val by omega] using hj
          · intro y _
            let x : Fin n → K := fun v =>
              if hv : v.val < r then 0 else y ⟨v.val - r, by omega⟩
            refine ⟨x, mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩, ?_⟩
            · dsimp only [P_K, x]; rw [eval_X, dite_eq_left i.isLt]
            · funext j
              dsimp only [x]
              rw [dite_eq_right (by omega : ¬(r + j.val < r))]
              congr 1; ext; dsimp; omega
        rw [hbij, card_univ, Fintype.card_fun, hcard_K, Fintype.card_fin]
      refine ⟨P_K, hdeg_K, ?_⟩
      rw [hncard_eq, hμ_eq]
      refine ⟨Nat.one_le_pow _ _ (by omega), dvd_rfl, fun hdvd1 => ?_⟩
      have hle := (Nat.pow_dvd_pow_iff_le_right (by omega : 1 < q)).mp hdvd1
      omega
    · -- Case 3: `2 ≤ D` and `S_d < n`.
      have hD2 : 2 ≤ D := by omega
      obtain ⟨i_max, _, hi_max⟩ :=
        Finset.exists_mem_eq_sup univ ⟨⟨0, hr⟩, mem_univ _⟩ d
      have hdi_max : d i_max = D := hi_max.symm
      let d_other : Fin r → ℕ := fun i => if i = i_max then 0 else d i
      set S_other := ∑ i : Fin r, d_other i
      have hS_split : S_other + D = S_d := by
        have h1 := (Finset.add_sum_erase univ d (mem_univ i_max)).symm
        have h2 := (Finset.add_sum_erase univ d_other (mem_univ i_max)).symm
        have heq_er : ∑ x ∈ univ.erase i_max, d_other x = ∑ x ∈ univ.erase i_max, d x :=
          Finset.sum_congr rfl fun x hx => ite_eq_right (Finset.ne_of_mem_erase hx)
        have h0_max : d_other i_max = 0 := ite_eq_left rfl
        change S_d = _ at h1
        change S_other = _ at h2
        omega
      set m := n - S_other
      have hm_eq : S_other + m = n := by omega
      have hm_ge : D + 1 ≤ m := by omega
      have hμ_eq : μ = (m - 1) / D := by
        dsimp only [μ]
        have : n - S_d + D - 1 = m - 1 := by omega
        rw [this]
      have hμ_ge1 : 1 ≤ μ := by
        rw [hμ_eq]
        exact (Nat.le_div_iff_mul_le (by omega : 0 < D)).mpr (by omega)
      -- Construct `G_m : MvPolynomial (Fin m) K` of degree `≤ D` with exact `q`-adic valuation `μ`.
      have hGm_exists : ∃ G_m : MvPolynomial (Fin m) K,
          G_m.totalDegree ≤ D ∧
          1 ≤ Set.ncard {z : Fin m → K | eval z G_m = 0} ∧
          q ^ μ ∣ Set.ncard {z : Fin m → K | eval z G_m = 0} ∧
          ¬ q ^ (μ + 1) ∣ Set.ncard {z : Fin m → K | eval z G_m = 0} := by
        have hdiv_mod := Nat.div_add_mod (m - 1) D
        rw [← hμ_eq, mul_comm D μ] at hdiv_mod
        have hmod_lt : (m - 1) % D < D := Nat.mod_lt _ (by omega)
        set ρ := (m - 1) % D + 1
        have hρ_range : 1 ≤ ρ ∧ ρ ≤ D := by omega
        have hm_decomp : μ * D + ρ = m := by omega
        by_cases hρ1 : ρ = 1
        · -- Subcase 3a: `ρ = 1`, `L = List.replicate μ D` + 1 free variable.
          let L := List.replicate μ D
          have hL_ne : L ≠ [] := fun h => by
            have := congrArg List.length h; simp [L] at this; omega
          have hL_len : L.length = μ := List.length_replicate
          have hL_sum : L.sum = μ * D := List.sum_replicate_nat
          have hL_ge2 : ∀ s ∈ L, 2 ≤ s := fun s hs => by
            rw [List.eq_of_mem_replicate hs]; exact hD2
          have hL_leD : ∀ s ∈ L, s ≤ D := fun s hs => by
            rw [List.eq_of_mem_replicate hs]
          have hL_S : L.length + 1 ≤ L.sum := by
            rw [hL_len, hL_sum]
            have : 2 * μ ≤ μ * D := by nlinarith
            omega
          obtain ⟨G, hG_deg, hG_pos, hG_dvd, hG_ndvd⟩ :=
            exists_normSum_exact_q_dvd_galoisField p f hf L hL_ne hL_ge2 hL_leD hL_S
          rw [hL_len] at hG_dvd hG_ndvd
          have hm_len : L.sum + 1 = m := by rw [hL_sum]; omega
          let G_m : MvPolynomial (Fin m) K :=
            MvPolynomial.rename (finCongr hm_len) (MvPolynomial.rename (Fin.castAdd 1) G)
          have hGm_deg : G_m.totalDegree ≤ D :=
            (MvPolynomial.totalDegree_rename_le _ _).trans
              ((MvPolynomial.totalDegree_rename_le _ _).trans hG_deg)
          -- Zero count of `G_m` is `q * #Z(G)`.
          have hGm_ncard : Set.ncard {z : Fin m → K | eval z G_m = 0} =
              q * Set.ncard {y : Fin L.sum → K | eval y G = 0} := by
            let sM := univ.filter fun z : Fin m → K => eval z G_m = 0
            let sL := univ.filter fun y : Fin L.sum → K => eval y G = 0
            have hsM : ({z : Fin m → K | eval z G_m = 0} : Set _) = ↑sM := by ext z; simp [sM]
            have hsL : ({y : Fin L.sum → K | eval y G = 0} : Set _) = ↑sL := by ext y; simp [sL]
            rw [hsM, hsL, Set.ncard_coe_finset, Set.ncard_coe_finset]
            have hbij : sM.card = ((univ : Finset K) ×ˢ sL).card := by
              refine Finset.card_bij
                (fun z _ => (z (finCongr hm_len (Fin.natAdd L.sum 0)),
                  (z ∘ finCongr hm_len) ∘ Fin.castAdd 1)) ?_ ?_ ?_
              · intro z hz
                have hz' := (mem_filter.mp hz).right
                dsimp only [G_m] at hz'
                rw [MvPolynomial.eval_rename, MvPolynomial.eval_rename] at hz'
                exact mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hz'⟩⟩
              · intro z₁ _ z₂ _ h
                have hfst := congrArg Prod.fst h
                have hsnd := congrArg Prod.snd h
                dsimp only at hfst hsnd
                funext v
                let v' := (finCongr hm_len).symm v
                have hv_eq : finCongr hm_len v' = v := Equiv.apply_symm_apply _ v
                by_cases hlt : v'.val < L.sum
                · have hc := congrFun hsnd ⟨v'.val, hlt⟩
                  dsimp only [Function.comp_apply] at hc
                  have hc' : Fin.castAdd 1 ⟨v'.val, hlt⟩ = v' := by ext; rfl
                  rwa [hc', hv_eq] at hc
                · have hnat : Fin.natAdd L.sum 0 = v' := by ext; dsimp; omega
                  rwa [hnat, hv_eq] at hfst
              · rintro ⟨a, y⟩ hay
                have hy' := (mem_filter.mp (mem_product.mp hay).right).right
                let z0 : Fin (L.sum + 1) → K := Fin.addCases y (fun _ => a)
                let z : Fin m → K := z0 ∘ (finCongr hm_len).symm
                refine ⟨z, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
                · dsimp only [G_m, z]
                  rw [MvPolynomial.eval_rename, MvPolynomial.eval_rename]
                  have hc1 : (z0 ∘ ⇑(finCongr hm_len).symm) ∘ ⇑(finCongr hm_len) = z0 :=
                    funext fun u => by simp
                  have hc2 : z0 ∘ Fin.castAdd 1 = y := funext fun u => by simp [z0]
                  rwa [hc1, hc2]
                · refine Prod.ext ?_ ?_
                  · simp [z, z0]
                  · funext u; simp [z, z0]
            rw [hbij, card_product, card_univ, hcard_K]
          refine ⟨G_m, hGm_deg, ?_⟩
          rw [hGm_ncard]
          refine ⟨le_trans (by simp) (Nat.mul_le_mul (by omega : 1 ≤ q) hG_pos), ?_, ?_⟩
          · conv_lhs => rw [show μ = 1 + (μ - 1) by omega, pow_add, pow_one]
            exact mul_dvd_mul_left q hG_dvd
          · intro hdvd1
            rw [pow_succ'] at hdvd1
            exact hG_ndvd ((Nat.mul_dvd_mul_iff_left (by omega : 0 < q)).mp hdvd1)
        · -- Subcase 3b: `2 ≤ ρ ≤ D`, `L = List.replicate μ D ++ [ρ]`.
          have hρ2 : 2 ≤ ρ := by omega
          let L := List.replicate μ D ++ [ρ]
          have hL_ne : L ≠ [] := by simp [L]
          have hL_len : L.length = μ + 1 := by simp [L]
          have hL_sum : L.sum = m := by
            simp only [L, List.sum_append, List.sum_replicate_nat, List.sum_singleton]
            exact hm_decomp
          have hL_ge2 : ∀ s ∈ L, 2 ≤ s := by
            intro s hs
            rcases List.mem_append.mp hs with hrep | hsing
            · rw [List.eq_of_mem_replicate hrep]; exact hD2
            · rw [List.mem_singleton.mp hsing]; exact hρ2
          have hL_leD : ∀ s ∈ L, s ≤ D := by
            intro s hs
            rcases List.mem_append.mp hs with hrep | hsing
            · rw [List.eq_of_mem_replicate hrep]
            · rw [List.mem_singleton.mp hsing]; exact hρ_range.right
          have hL_S : L.length + 1 ≤ L.sum := by
            rw [hL_len, hL_sum]
            have : 2 * μ ≤ μ * D := by nlinarith
            omega
          obtain ⟨G, hG_deg, hG_pos, hG_dvd, hG_ndvd⟩ :=
            exists_normSum_exact_q_dvd_galoisField p f hf L hL_ne hL_ge2 hL_leD hL_S
          rw [hL_len, Nat.add_sub_cancel] at hG_dvd
          rw [hL_len] at hG_ndvd
          let G_m : MvPolynomial (Fin m) K := MvPolynomial.rename (finCongr hL_sum) G
          have hGm_deg : G_m.totalDegree ≤ D :=
            (MvPolynomial.totalDegree_rename_le _ _).trans hG_deg
          have hGm_ncard : Set.ncard {z : Fin m → K | eval z G_m = 0} =
              Set.ncard {y : Fin L.sum → K | eval y G = 0} := by
            let sM := univ.filter fun z : Fin m → K => eval z G_m = 0
            let sL := univ.filter fun y : Fin L.sum → K => eval y G = 0
            have hsM : ({z : Fin m → K | eval z G_m = 0} : Set _) = ↑sM := by ext z; simp [sM]
            have hsL : ({y : Fin L.sum → K | eval y G = 0} : Set _) = ↑sL := by ext y; simp [sL]
            rw [hsM, hsL, Set.ncard_coe_finset, Set.ncard_coe_finset]
            refine Finset.card_bij (fun z _ => z ∘ finCongr hL_sum) ?_ ?_ ?_
            · intro z hz
              have hz' := (mem_filter.mp hz).right
              dsimp only [G_m] at hz'
              rw [MvPolynomial.eval_rename] at hz'
              exact mem_filter.mpr ⟨mem_univ _, hz'⟩
            · intro z₁ _ z₂ _ h
              funext v
              have := congrFun h ((finCongr hL_sum).symm v)
              simpa using this
            · intro y hy
              have hy' := (mem_filter.mp hy).right
              refine ⟨y ∘ (finCongr hL_sum).symm, mem_filter.mpr ⟨mem_univ _, ?_⟩,
                funext fun u => by simp⟩
              dsimp only [G_m]
              rw [MvPolynomial.eval_rename]
              have hc : (y ∘ ⇑(finCongr hL_sum).symm) ∘ ⇑(finCongr hL_sum) = y :=
                funext fun u => by simp
              rwa [hc]
          refine ⟨G_m, hGm_deg, ?_⟩
          rw [hGm_ncard]
          exact ⟨hG_pos, hG_dvd, hG_ndvd⟩
      obtain ⟨G_m, hGm_deg, hGm_pos, hGm_dvd, hGm_ndvd⟩ := hGm_exists
      obtain ⟨P_other, hPo_deg, hPo_zero⟩ :=
        exists_unique_common_zero_of_le_sum p f hf r S_other d_other le_rfl
      -- Since `(P_other i_max).totalDegree ≤ 0` and `eval 0 (P_other i_max) = 0`, it vanishes!
      have hPo_max_zero : ∀ y : Fin S_other → K, eval y (P_other i_max) = 0 := by
        have hdeg0 : (P_other i_max).totalDegree = 0 := by
          have := hPo_deg i_max
          dsimp only [d_other] at this
          rw [ite_eq_left rfl] at this
          omega
        have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
        have hev0 : eval 0 (P_other i_max) = 0 := (hPo_zero 0).mpr rfl i_max
        rw [hC, eval_C] at hev0
        intro y
        rw [hC, eval_C, hev0]
      let Q_comb : Fin r → MvPolynomial (Fin (S_other + m)) K := fun i =>
        if i = i_max then MvPolynomial.rename (Fin.natAdd S_other) G_m
        else MvPolynomial.rename (Fin.castAdd m) (P_other i)
      let P_K : Fin r → MvPolynomial (Fin n) K :=
        fun i => MvPolynomial.rename (finCongr hm_eq) (Q_comb i)
      have hPK_deg : ∀ i : Fin r, (P_K i).totalDegree ≤ d i := fun i => by
        refine (MvPolynomial.totalDegree_rename_le _ _).trans ?_
        dsimp only [Q_comb]
        by_cases hi : i = i_max
        · rw [ite_eq_left hi, hi, hdi_max]
          exact (MvPolynomial.totalDegree_rename_le _ _).trans hGm_deg
        · rw [ite_eq_right hi]
          have h1 := (MvPolynomial.totalDegree_rename_le (Fin.castAdd m) (P_other i)).trans
            (hPo_deg i)
          dsimp only [d_other] at h1
          rwa [ite_eq_right hi] at h1
      have hPK_ncard : Set.ncard {x : Fin n → K | ∀ i : Fin r, eval x (P_K i) = 0} =
          Set.ncard {z : Fin m → K | eval z G_m = 0} := by
        let sN := univ.filter fun x : Fin n → K => ∀ i : Fin r, eval x (P_K i) = 0
        let sM := univ.filter fun z : Fin m → K => eval z G_m = 0
        have hsN : ({x : Fin n → K | ∀ i : Fin r, eval x (P_K i) = 0} : Set _) = ↑sN := by
          ext x; simp [sN]
        have hsM : ({z : Fin m → K | eval z G_m = 0} : Set _) = ↑sM := by
          ext z; simp [sM]
        rw [hsN, hsM, Set.ncard_coe_finset, Set.ncard_coe_finset]
        refine Finset.card_bij (fun x _ => (x ∘ finCongr hm_eq) ∘ Fin.natAdd S_other) ?_ ?_ ?_
        · intro x hx
          have hx' := (mem_filter.mp hx).right i_max
          dsimp only [P_K, Q_comb] at hx'
          rw [ite_eq_left rfl, MvPolynomial.eval_rename, MvPolynomial.eval_rename] at hx'
          exact mem_filter.mpr ⟨mem_univ _, hx'⟩
        · intro x₁ hx₁ x₂ hx₂ h
          have hy_zero : ∀ x ∈ sN, (x ∘ finCongr hm_eq) ∘ Fin.castAdd m = 0 := by
            intro x hx
            refine (hPo_zero _).mp fun i => ?_
            by_cases hi : i = i_max
            · rw [hi]; exact hPo_max_zero _
            · have hxi := (mem_filter.mp hx).right i
              dsimp only [P_K, Q_comb] at hxi
              rwa [ite_eq_right hi, MvPolynomial.eval_rename, MvPolynomial.eval_rename] at hxi
          have hy₁ := hy_zero x₁ hx₁
          have hy₂ := hy_zero x₂ hx₂
          funext v
          let v' := (finCongr hm_eq).symm v
          have hv_eq : finCongr hm_eq v' = v := Equiv.apply_symm_apply _ v
          by_cases hlt : v'.val < S_other
          · have hc₁ := congrFun hy₁ ⟨v'.val, hlt⟩
            have hc₂ := congrFun hy₂ ⟨v'.val, hlt⟩
            dsimp only [Function.comp_apply, Pi.zero_apply] at hc₁ hc₂
            have hc' : Fin.castAdd m ⟨v'.val, hlt⟩ = v' := by ext; rfl
            rw [hc', hv_eq] at hc₁ hc₂
            exact hc₁.trans hc₂.symm
          · have hc := congrFun h ⟨v'.val - S_other, by omega⟩
            dsimp only [Function.comp_apply] at hc
            have hn' : Fin.natAdd S_other ⟨v'.val - S_other, by omega⟩ = v' := by
              ext; dsimp; omega
            rwa [hn', hv_eq] at hc
        · intro z hz
          have hz' := (mem_filter.mp hz).right
          let x0 : Fin (S_other + m) → K := Fin.addCases 0 z
          let x : Fin n → K := x0 ∘ (finCongr hm_eq).symm
          refine ⟨x, mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩, ?_⟩
          · dsimp only [P_K, Q_comb, x]
            rw [MvPolynomial.eval_rename]
            have hc1 : (x0 ∘ ⇑(finCongr hm_eq).symm) ∘ ⇑(finCongr hm_eq) = x0 :=
              funext fun u => by simp
            rw [hc1]
            by_cases hi : i = i_max
            · rw [ite_eq_left hi, MvPolynomial.eval_rename]
              have hc2 : x0 ∘ Fin.natAdd S_other = z := funext fun u => by simp [x0]
              rwa [hc2]
            · rw [ite_eq_right hi, MvPolynomial.eval_rename]
              have hc2 : x0 ∘ Fin.castAdd m = 0 := funext fun u => by simp [x0]
              rw [hc2]
              exact (hPo_zero 0).mpr rfl i
          · funext u; simp [x, x0]
      refine ⟨P_K, hPK_deg, ?_⟩
      rw [hPK_ncard]
      exact ⟨hGm_pos, hGm_dvd, hGm_ndvd⟩

section MorenoMorenoExtremalAndKLP

private theorem pWeightDegree_finset_sum_le {ι σ R : Type*} [CommRing R] (p B : ℕ)
    (s : Finset ι) (g : ι → MvPolynomial σ R) (hg : ∀ i ∈ s, pWeightDegree p (g i) ≤ B) :
    pWeightDegree p (∑ i ∈ s, g i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pWeightDegree]
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (pWeightDegree_add_le p _ _).trans
      (Nat.max_le.mpr ⟨hg a (mem_insert_self a s), ih fun i hi => hg i (mem_insert_of_mem hi)⟩)

private theorem pWeightDegree_C_eq_zero {σ R : Type*} [CommSemiring R] (p : ℕ) (c : R) :
    pWeightDegree p (C c : MvPolynomial σ R) = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  rw [pWeightDegree]
  refine Finset.sup_le fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
  by_cases hm0 : 0 = m
  · subst hm0; simp [frobeniusPWeight]
  · rw [ite_eq_right hm0] at hm; exact absurd rfl hm

private theorem pWeightDegree_pow_le {σ R : Type*} [CommSemiring R] {p : ℕ} (hp : p.Prime)
    (P : MvPolynomial σ R) :
    ∀ k : ℕ, pWeightDegree p (P ^ k) ≤ k * pWeightDegree p P
  | 0 => by
    rw [pow_zero, zero_mul, ← C_1, pWeightDegree_C_eq_zero]
  | k + 1 => by
    rw [pow_succ', add_mul, one_mul, add_comm (k * pWeightDegree p P)]
    exact (pWeightDegree_mul_le hp.two_le P (P ^ k)).trans
      (Nat.add_le_add_left (pWeightDegree_pow_le hp P k) _)

private theorem pWeightDegree_finset_prod_le {ι σ R : Type*} [CommSemiring R] {p : ℕ}
    (hp : p.Prime) (s : Finset ι) (g : ι → MvPolynomial σ R) (b : ι → ℕ)
    (hb : ∀ i ∈ s, pWeightDegree p (g i) ≤ b i) :
    pWeightDegree p (∏ i ∈ s, g i) ≤ ∑ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, sum_empty, ← C_1, pWeightDegree_C_eq_zero]
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact (pWeightDegree_mul_le hp.two_le _ _).trans
      (Nat.add_le_add (hb a (mem_insert_self a s)) (ih fun i hi => hb i (mem_insert_of_mem hi)))

private theorem card_filter_eval_eq_zero_le_natDegree {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (g : Polynomial F) (hg : g ≠ 0) :
    (univ.filter fun a : F => g.eval a = 0).card ≤ g.natDegree := by
  have hsub : (univ.filter fun a : F => g.eval a = 0) ⊆ g.roots.toFinset := by
    intro a ha
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hg]
    exact (mem_filter.mp ha).right
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le g.roots).trans (Polynomial.card_roots' g))

/-- **Unit-exact optimality of Moreno–Moreno's theorem (1995):** for every finite field `F` of
cardinality `p ^ f`, every `n : ℕ`, every `r ≥ 1`, and every positive `p`-weight tuple
`w : Fin r → ℕ`, there exists a system `P` with `pWeightDegree p (P i) ≤ w i`, nonempty zero set,
and exact `p`-adic valuation `μ = (f * (n - ∑ i, w i) + W - 1) / W` (`p ^ μ ∣ #Z` and
`¬ p ^ (μ + 1) ∣ #Z`). In particular, `p ^ μ` cannot be strengthened to `q ^ ⌈(n - ∑ w i) / W⌉`
over any non-prime finite field `F` (`f ≥ 2`). -/
theorem exists_common_zeros_exact_morenoMoreno_valuation (F : Type u) [Field F] [Fintype F]
    {p f : ℕ} [Fact p.Prime] (hcard : Fintype.card F = p ^ f)
    (n r : ℕ) (hr : 1 ≤ r) (w : Fin r → ℕ) (hw : ∀ i : Fin r, 1 ≤ w i) :
    let W := univ.sup w
    let μ := (f * (n - ∑ i : Fin r, w i) + W - 1) / W
    ∃ P : Fin r → MvPolynomial (Fin n) F,
      (∀ i : Fin r, pWeightDegree p (P i) ≤ w i) ∧
      1 ≤ Set.ncard {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} ∧
      p ^ μ ∣ Set.ncard {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} ∧
      ¬ p ^ (μ + 1) ∣ Set.ncard {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} := by
  classical
  dsimp only
  have hp : p.Prime := Fact.out
  have hf : 1 ≤ f := by
    have hge2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    by_contra hf0
    have : f = 0 := by omega
    rw [this, pow_zero] at hcard; omega
  have hf_ne : f ≠ 0 := by omega
  have : CharP F p := charP_of_card_eq_prime_pow F hcard
  let : Algebra (ZMod p) F := ZMod.algebra F p
  let K := GaloisField p f
  let : Fintype K := Fintype.ofFinite K
  let e : F ≃+* K := (GaloisField.algEquivGaloisFieldOfFintype p f hcard).toRingEquiv
  have : CharP K p := by
    refine ⟨fun m => ?_⟩
    rw [← map_natCast e, map_eq_zero_iff e e.injective, CharP.cast_eq_zero_iff F p m]
  have hcard_K : Fintype.card K = p ^ f := (Fintype.card_congr e.toEquiv).symm.trans hcard
  set W := univ.sup w
  set μ := (f * (n - ∑ i : Fin r, w i) + W - 1) / W
  suffices hK : ∃ P_K : Fin r → MvPolynomial (Fin n) K,
      (∀ i : Fin r, pWeightDegree p (P_K i) ≤ w i) ∧
      1 ≤ Set.ncard {x : Fin n → K | ∀ i : Fin r, eval x (P_K i) = 0} ∧
      p ^ μ ∣ Set.ncard {x : Fin n → K | ∀ i : Fin r, eval x (P_K i) = 0} ∧
      ¬ p ^ (μ + 1) ∣ Set.ncard {x : Fin n → K | ∀ i : Fin r, eval x (P_K i) = 0} by
    obtain ⟨P_K, hw_K, h1, hdvd, hndvd⟩ := hK
    refine ⟨fun i => (P_K i).map e.symm.toRingHom,
      fun i => (pWeightDegree_map_ringEquiv e.symm p (P_K i)).le.trans (hw_K i), ?_⟩
    dsimp only
    rw [← common_zeros_congr_ringEquiv e.symm P_K]
    exact ⟨h1, hdvd, hndvd⟩
  -- Fix a `ZMod p`-basis `b` of `K = GaloisField p f`.
  let b : Module.Basis (Fin f) (ZMod p) K :=
    (Module.finBasis (ZMod p) K).reindex (finCongr (GaloisField.finrank p hf_ne))
  -- Build `p`-linearized coordinate polynomials via bijectivity of `ev`.
  let ev (c : Fin f → K) : Fin f → K := fun m => ∑ ℓ : Fin f, c ℓ * (b m) ^ (p ^ ℓ.val)
  have hev_lin : ∀ (c : Fin f → K) (x : K),
      (∑ ℓ : Fin f, c ℓ * x ^ (p ^ ℓ.val)) =
        ∑ m : Fin f, algebraMap (ZMod p) K (b.repr x m) * ev c m := by
    intro c x
    conv_lhs => rw [← b.sum_repr x]
    have hpow_sum : ∀ ℓ : Fin f,
        (∑ m : Fin f, b.repr x m • b m) ^ (p ^ ℓ.val) =
          ∑ m : Fin f, algebraMap (ZMod p) K (b.repr x m) * (b m) ^ (p ^ ℓ.val) := by
      intro ℓ
      have hrec : ∀ s : Finset (Fin f),
          (∑ m ∈ s, b.repr x m • b m) ^ (p ^ ℓ.val) =
            ∑ m ∈ s, algebraMap (ZMod p) K (b.repr x m) * (b m) ^ (p ^ ℓ.val) := by
        intro s
        induction s using Finset.induction_on with
        | empty => rw [sum_empty, sum_empty, zero_pow (pow_ne_zero _ hp.ne_zero)]
        | @insert m s hm ih =>
          rw [sum_insert hm, sum_insert hm, add_pow_char_pow, ih, Algebra.smul_def, mul_pow,
            ← map_pow, ZMod.pow_card_pow]
      exact hrec univ
    simp_rw [hpow_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [ev]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ _ => by ring
  have hev_bij : Function.Bijective ev := by
    refine Finite.injective_iff_bijective.mp fun c₁ c₂ h => ?_
    let d_c : Fin f → K := fun ℓ => c₁ ℓ - c₂ ℓ
    have hd_all : ∀ x : K, (∑ ℓ : Fin f, d_c ℓ * x ^ (p ^ ℓ.val)) = 0 := by
      intro x
      have h1 := hev_lin c₁ x
      have h2 := hev_lin c₂ x
      rw [h] at h1
      have hsub : (∑ ℓ : Fin f, c₁ ℓ * x ^ (p ^ ℓ.val)) -
          (∑ ℓ : Fin f, c₂ ℓ * x ^ (p ^ ℓ.val)) = 0 := sub_eq_zero.mpr (h1.trans h2.symm)
      rw [← Finset.sum_sub_distrib] at hsub
      simpa only [d_c, sub_mul] using hsub
    let g : Polynomial K := ∑ ℓ : Fin f, Polynomial.C (d_c ℓ) * Polynomial.X ^ (p ^ ℓ.val)
    have hg0 : g = 0 := by
      by_contra hg_ne
      have hdeg_le : g.natDegree ≤ p ^ (f - 1) := by
        refine Polynomial.natDegree_sum_le_of_forall_le univ _ fun ℓ _ => ?_
        refine Polynomial.natDegree_C_mul_X_pow_le (d_c ℓ) (p ^ ℓ.val) |>.trans ?_
        exact Nat.pow_le_pow_right hp.pos (by omega : ℓ.val ≤ f - 1)
      have hdeg_lt : g.natDegree < Fintype.card K := by
        rw [hcard_K]
        exact hdeg_le.trans_lt (Nat.pow_lt_pow_right hp.one_lt (by omega : f - 1 < f))
      have hall_roots : (univ.filter fun x : K => g.eval x = 0) = univ := by
        ext x
        simp only [mem_filter, mem_univ, true_and, iff_true]
        dsimp only [g]
        rw [Polynomial.eval_finsetSum]
        have hpt : (∑ ℓ : Fin f, (Polynomial.C (d_c ℓ) * Polynomial.X ^ p ^ ℓ.val).eval x) =
            ∑ ℓ : Fin f, d_c ℓ * x ^ p ^ ℓ.val :=
          Finset.sum_congr rfl fun ℓ _ => by simp
        rw [hpt]
        exact hd_all x
      have hcard_le := card_filter_eval_eq_zero_le_natDegree g hg_ne
      rw [hall_roots, card_univ] at hcard_le
      omega
    funext ℓ
    have hcoeff : g.coeff (p ^ ℓ.val) = d_c ℓ := by
      dsimp only [g]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single ℓ]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
      · intro ℓ' _ hne
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hp_ne : p ^ ℓ.val ≠ p ^ ℓ'.val := fun hp_eq =>
          hne (Fin.ext (Nat.pow_right_injective hp.two_le hp_eq)).symm
        rw [ite_eq_right hp_ne, mul_zero]
      · intro hnot; exact absurd (mem_univ ℓ) hnot
    rw [hg0, Polynomial.coeff_zero] at hcoeff
    exact sub_eq_zero.mp hcoeff.symm
  -- Choose `c_coord j` realizing `x ↦ algebraMap (ZMod p) K (b.repr x j)`.
  have hcoord : ∀ j : Fin f, ∃ c : Fin f → K,
      ∀ x : K, (∑ ℓ : Fin f, c ℓ * x ^ (p ^ ℓ.val)) = algebraMap (ZMod p) K (b.repr x j) := by
    intro j
    obtain ⟨c, hc⟩ := hev_bij.surjective (fun m => if m = j then 1 else 0)
    refine ⟨c, fun x => ?_⟩
    rw [hev_lin c x, hc]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, ite_true]
  choose c_coord hc_coord using hcoord
  let LPoly (v : Fin n) (j : Fin f) : MvPolynomial (Fin n) K :=
    ∑ ℓ : Fin f, C (c_coord j ℓ) * (X v) ^ (p ^ ℓ.val)
  have hL_wt : ∀ (v : Fin n) (j : Fin f), pWeightDegree p (LPoly v j) ≤ 1 := fun v j => by
    refine pWeightDegree_finset_sum_le p 1 univ _ fun ℓ _ => ?_
    refine (pWeightDegree_mul_le hp.two_le _ _).trans ?_
    rw [pWeightDegree_C_eq_zero, zero_add, pWeightDegree_X_pow_prime_pow hp.two_le v ℓ.val]
  have hL_eval : ∀ (x : Fin n → K) (v : Fin n) (j : Fin f),
      eval x (LPoly v j) = algebraMap (ZMod p) K (b.repr (x v) j) := fun x v j => by
    simp only [LPoly, map_sum, map_mul, eval_C, map_pow, eval_X]
    exact hc_coord j (x v)
  -- Apply Katz's exact extremal over `ZMod p` on `r * f` equations in `n * f` variables.
  let d' : Fin (r * f) → ℕ := fun ik => w (finProdFinEquiv.symm ik).fst
  have hd'_ge1 : ∀ ik : Fin (r * f), 1 ≤ d' ik := fun ik => hw _
  have hrf_ge1 : 1 ≤ r * f := Nat.mul_le_mul hr hf
  obtain ⟨Q, hQ_deg, hQ_pos, hQ_dvd, hQ_ndvd⟩ :=
    exists_common_zeros_exact_katz_valuation (ZMod p) (n * f) (r * f) hrf_ge1 d' hd'_ge1
  have hsup_eq : univ.sup d' = W := by
    apply le_antisymm
    · refine Finset.sup_le fun ik _ => ?_
      exact Finset.le_sup (f := w) (mem_univ (finProdFinEquiv.symm ik).fst)
    · refine Finset.sup_le fun i _ => ?_
      let ik := finProdFinEquiv (i, ⟨0, hf⟩)
      have h1 : w i = d' ik := by
        dsimp only [d', ik]; rw [Equiv.symm_apply_apply]
      rw [h1]
      exact Finset.le_sup (f := d') (mem_univ ik)
  have hsum_eq : ∑ ik : Fin (r * f), d' ik = f * ∑ i : Fin r, w i := by
    dsimp only [d']
    have h2 : (∑ ik : Fin (r * f), w (finProdFinEquiv.symm ik).fst) =
        ∑ p_ik : Fin r × Fin f, w p_ik.fst :=
      Equiv.sum_comp finProdFinEquiv.symm (fun p_ik : Fin r × Fin f => w p_ik.fst)
    rw [h2, Fintype.sum_prod_type]
    simp only [sum_const, card_fin, smul_eq_mul]
    rw [← Finset.mul_sum]
  have hμ_match : (n * f - ∑ ik : Fin (r * f), d' ik + univ.sup d' - 1) / univ.sup d' = μ := by
    rw [hsup_eq, hsum_eq, mul_comm n f, ← Nat.mul_sub_left_distrib]
  rw [ZMod.card p, hμ_match] at hQ_dvd hQ_ndvd
  -- Substitute `LPoly` into each `Q ik` and pack blocks of `f` equations via basis `b`.
  let g_sub (vj : Fin (n * f)) : MvPolynomial (Fin n) K :=
    LPoly (finProdFinEquiv.symm vj).fst (finProdFinEquiv.symm vj).snd
  let substQ (ik : Fin (r * f)) : MvPolynomial (Fin n) K :=
    ∑ m ∈ (Q ik).support,
      C (algebraMap (ZMod p) K ((Q ik).coeff m)) *
        ∏ vj ∈ m.support, (g_sub vj) ^ (m vj)
  have hsubst_wt : ∀ ik : Fin (r * f), pWeightDegree p (substQ ik) ≤ d' ik := fun ik => by
    refine pWeightDegree_finset_sum_le p (d' ik) (Q ik).support _ fun m hm => ?_
    refine (pWeightDegree_mul_le hp.two_le _ _).trans ?_
    rw [pWeightDegree_C_eq_zero, zero_add]
    have hprod_le : pWeightDegree p (∏ vj ∈ m.support, (g_sub vj) ^ (m vj)) ≤
        ∑ vj ∈ m.support, m vj := by
      refine pWeightDegree_finset_prod_le hp m.support _ (fun vj => m vj) fun vj _ => ?_
      refine (pWeightDegree_pow_le hp (g_sub vj) (m vj)).trans ?_
      have h1 := hL_wt (finProdFinEquiv.symm vj).fst (finProdFinEquiv.symm vj).snd
      exact (Nat.mul_le_mul_left (m vj) h1).trans (Nat.mul_one _).le
    exact hprod_le.trans ((MvPolynomial.le_totalDegree hm).trans (hQ_deg ik))
  let yMap (x : Fin n → K) : Fin (n * f) → ZMod p :=
    fun vj => b.repr (x (finProdFinEquiv.symm vj).fst) (finProdFinEquiv.symm vj).snd
  have hsubst_eval : ∀ (x : Fin n → K) (ik : Fin (r * f)),
      eval x (substQ ik) = algebraMap (ZMod p) K (eval (yMap x) (Q ik)) := fun x ik => by
    dsimp only [substQ]
    rw [map_sum]
    conv_rhs => rw [(Q ik).as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, eval_C, map_prod, MvPolynomial.eval_monomial, map_mul, Finsupp.prod, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun vj _ => ?_
    rw [map_pow, map_pow]
    congr 1
    exact hL_eval x (finProdFinEquiv.symm vj).fst (finProdFinEquiv.symm vj).snd
  let P_K (i : Fin r) : MvPolynomial (Fin n) K :=
    ∑ k : Fin f, C (b k) * substQ (finProdFinEquiv (i, k))
  have hPK_wt : ∀ i : Fin r, pWeightDegree p (P_K i) ≤ w i := fun i => by
    refine pWeightDegree_finset_sum_le p (w i) univ _ fun k _ => ?_
    refine (pWeightDegree_mul_le hp.two_le _ _).trans ?_
    rw [pWeightDegree_C_eq_zero, zero_add]
    have h1 := hsubst_wt (finProdFinEquiv (i, k))
    dsimp only [d'] at h1
    rwa [Equiv.symm_apply_apply] at h1
  have hPK_ncard : Set.ncard {x : Fin n → K | ∀ i : Fin r, eval x (P_K i) = 0} =
      Set.ncard {y : Fin (n * f) → ZMod p | ∀ ik : Fin (r * f), eval y (Q ik) = 0} := by
    let sK := univ.filter fun x : Fin n → K => ∀ i : Fin r, eval x (P_K i) = 0
    let sZ := univ.filter fun y : Fin (n * f) → ZMod p => ∀ ik : Fin (r * f), eval y (Q ik) = 0
    have hsK : ({x : Fin n → K | ∀ i : Fin r, eval x (P_K i) = 0} : Set _) = ↑sK := by
      ext x; simp [sK]
    have hsZ : ({y : Fin (n * f) → ZMod p | ∀ ik, eval y (Q ik) = 0} : Set _) = ↑sZ := by
      ext y; simp [sZ]
    rw [hsK, hsZ, Set.ncard_coe_finset, Set.ncard_coe_finset]
    have heval_PK : ∀ (x : Fin n → K) (i : Fin r),
        eval x (P_K i) = 0 ↔ ∀ k : Fin f, eval (yMap x) (Q (finProdFinEquiv (i, k))) = 0 := by
      intro x i
      have hsum_eq_b : eval x (P_K i) =
          ∑ k : Fin f, eval (yMap x) (Q (finProdFinEquiv (i, k))) • b k := by
        dsimp only [P_K]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, eval_C, hsubst_eval, Algebra.smul_def, mul_comm]
      rw [hsum_eq_b]
      constructor
      · intro h0 k
        have hrp := congrArg (fun u => b.repr u k) h0
        simpa [map_sum, map_smul, b.repr_self, Finsupp.single_apply] using hrp
      · intro hall
        exact Finset.sum_eq_zero fun k _ => by rw [hall k, zero_smul]
    refine Finset.card_bij (fun x _ => yMap x) ?_ ?_ ?_
    · intro x hx
      have hx' := (mem_filter.mp hx).right
      refine mem_filter.mpr ⟨mem_univ _, fun ik => ?_⟩
      obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective ik
      exact (heval_PK x i).mp (hx' i) k
    · intro x₁ _ x₂ _ h
      funext v
      apply b.repr.injective
      ext j
      have hval := congrFun h (finProdFinEquiv (v, j))
      dsimp only [yMap] at hval
      rwa [Equiv.symm_apply_apply] at hval
    · intro y hy
      have hy' := (mem_filter.mp hy).right
      let x : Fin n → K := fun v => b.equivFun.symm (fun j => y (finProdFinEquiv (v, j)))
      have hy_eq : yMap x = y := by
        funext vj
        dsimp only [yMap, x]
        have hrepr : ∀ (g_f : Fin f → ZMod p) (j₀ : Fin f),
            b.repr (b.equivFun.symm g_f) j₀ = g_f j₀ := fun g_f j₀ => by
          change b.equivFun (b.equivFun.symm g_f) j₀ = g_f j₀
          rw [LinearEquiv.apply_symm_apply]
        rw [hrepr, Prod.mk.eta, Equiv.apply_symm_apply]
      refine ⟨x, mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩, hy_eq⟩
      rw [heval_PK, hy_eq]
      intro k
      exact hy' (finProdFinEquiv (i, k))
  refine ⟨P_K, hPK_wt, ?_⟩
  rw [hPK_ncard]
  exact ⟨hQ_pos, hQ_dvd, hQ_ndvd⟩

/-- **Bidirectional strict separation (Moreno–Moreno strictly beats Ax–Katz):** for every finite
field `F` (`|F| = p ^ f`), every `n ≥ 2`, and every `a` with `n ≤ p ^ a`, the Frobenius diagonal
polynomial `∑ v, X v ^ (p ^ a)` has `totalDegree = p ^ a` (so Ax–Katz yields the trivial exponent
`0`) and `pWeightDegree = 1`, while its zero set has exact cardinality `|F| ^ (n - 1)` (matching
Moreno–Moreno's divisibility `p ^ (f * (n - 1)) ∣ #Z`). -/
theorem exists_frobenius_morenoMoreno_beats_katz (F : Type u) [Field F] [Fintype F]
    {p f n a : ℕ} [Fact p.Prime] (hcard : Fintype.card F = p ^ f) (hn : 2 ≤ n) (ha : n ≤ p ^ a) :
    ∃ P : MvPolynomial (Fin n) F,
      P.totalDegree = p ^ a ∧
      pWeightDegree p P = 1 ∧
      (n + P.totalDegree - 1) / P.totalDegree - 1 = 0 ∧
      Set.ncard {x : Fin n → F | eval x P = 0} = Fintype.card F ^ (n - 1) := by
  classical
  have hp : p.Prime := Fact.out
  have : CharP F p := charP_of_card_eq_prime_pow F hcard
  let P : MvPolynomial (Fin n) F := ∑ v : Fin n, (X v : MvPolynomial (Fin n) F) ^ (p ^ a)
  let v₀ : Fin n := ⟨0, by omega⟩
  let m₀ : Fin n →₀ ℕ := Finsupp.single v₀ (p ^ a)
  have hm₀_mem : m₀ ∈ P.support := by
    rw [MvPolynomial.mem_support_iff]
    have hcoeff : P.coeff m₀ = 1 := by
      dsimp only [P]
      rw [MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single v₀]
      · simp [m₀, MvPolynomial.X_pow_eq_monomial]
      · intro v _ hv
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        refine ite_eq_right fun h_eq => hv ?_
        have hval := Finsupp.ext_iff.mp h_eq v
        dsimp only [m₀] at hval
        rw [Finsupp.single_eq_same, Finsupp.single_apply, ite_eq_right (Ne.symm hv)] at hval
        omega
      · intro hnot; exact absurd (mem_univ v₀) hnot
    rw [hcoeff]
    exact one_ne_zero
  have hdeg : P.totalDegree = p ^ a := by
    apply le_antisymm
    · refine MvPolynomial.totalDegree_finsetSum_le fun v _ => ?_
      rw [MvPolynomial.totalDegree_X_pow]
    · have h1 := MvPolynomial.le_totalDegree hm₀_mem
      simpa [m₀] using h1
  have hwt : pWeightDegree p P = 1 := by
    apply le_antisymm
    · refine pWeightDegree_finset_sum_le p 1 univ _ fun v _ => ?_
      rw [pWeightDegree_X_pow_prime_pow hp.two_le v a]
    · have h1 : frobeniusPWeight p m₀ ≤ pWeightDegree p P :=
        Finset.le_sup (f := frobeniusPWeight p) hm₀_mem
      have hm₀_wt : frobeniusPWeight p m₀ = 1 := by
        dsimp only [frobeniusPWeight, m₀]
        rw [Finsupp.sum_single_index (by simp)]
        change digitSum p (p ^ a) = 1
        have h1' := digitSum_mul_pow hp.two_le 1 a
        rw [one_mul] at h1'
        rw [h1', digitSum_of_lt hp.two_le hp.one_lt]
      rwa [hm₀_wt] at h1
  have hkatz0 : (n + P.totalDegree - 1) / P.totalDegree - 1 = 0 := by
    rw [hdeg]
    have hle1 : (n + p ^ a - 1) / p ^ a ≤ 1 :=
      (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < p ^ a)).mpr (by omega)
    omega
  -- `x ↦ x ^ (p ^ a)` is injective (hence bijective) on `F`.
  have hbij_pow : Function.Bijective (fun c : F => c ^ (p ^ a)) := by
    refine Finite.injective_iff_bijective.mp fun c₁ c₂ hc => ?_
    have hdiff : (c₁ + (-c₂)) ^ (p ^ a) = 0 := by
      rw [add_pow_char_pow]
      have hneg : (-c₂) ^ (p ^ a) = -(c₂ ^ (p ^ a)) := by
        have h0 : (c₂ + (-c₂)) ^ (p ^ a) = c₂ ^ (p ^ a) + (-c₂) ^ (p ^ a) :=
          add_pow_char_pow c₂ (-c₂) p a
        rw [add_neg_cancel, zero_pow (by omega : p ^ a ≠ 0)] at h0
        exact eq_neg_of_add_eq_zero_right h0.symm
      rw [hneg, hc, add_neg_cancel]
    rw [← sub_eq_add_neg] at hdiff
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by omega : p ^ a ≠ 0)).mp hdiff)
  let epow := Equiv.ofBijective _ hbij_pow
  have hncard : Set.ncard {x : Fin n → F | eval x P = 0} = Fintype.card F ^ (n - 1) := by
    let sZ := univ.filter fun x : Fin n → F => eval x P = 0
    have hsZ : ({x : Fin n → F | eval x P = 0} : Set _) = ↑sZ := by ext x; simp [sZ]
    rw [hsZ, Set.ncard_coe_finset]
    let n' := n - 1
    have hn_eq : n' + 1 = n := by omega
    have hbij : sZ.card = (univ : Finset (Fin n' → F)).card := by
      refine Finset.card_bij
        (fun x _ j => x ⟨j.val + 1, by omega⟩) ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro x₁ hx₁ x₂ hx₂ h
        have he₁ := (mem_filter.mp hx₁).right
        have he₂ := (mem_filter.mp hx₂).right
        dsimp only [P] at he₁ he₂
        simp only [map_sum, map_pow, eval_X] at he₁ he₂
        rw [← Finset.add_sum_erase _ _ (mem_univ v₀)] at he₁ he₂
        have hrest : ∑ x ∈ univ.erase v₀, x₁ x ^ p ^ a = ∑ x ∈ univ.erase v₀, x₂ x ^ p ^ a := by
          refine Finset.sum_congr rfl fun v hv => ?_
          have hv0 : v.val ≠ 0 := fun h0 => (Finset.ne_of_mem_erase hv) (Fin.ext h0)
          have hj := congrFun h ⟨v.val - 1, by omega⟩
          dsimp only at hj
          have hidx : (⟨v.val - 1 + 1, by omega⟩ : Fin n) = v := by ext; dsimp; omega
          rw [hidx] at hj
          rw [hj]
        rw [hrest] at he₁
        have hp_eq0 : x₁ v₀ ^ p ^ a = x₂ v₀ ^ p ^ a := by linear_combination he₁ - he₂
        have hx0 := hbij_pow.injective hp_eq0
        funext v
        by_cases hv0 : v.val = 0
        · have hveq : v = v₀ := Fin.ext hv0
          rwa [hveq]
        · have hj := congrFun h ⟨v.val - 1, by omega⟩
          simpa [show v.val - 1 + 1 = v.val by omega] using hj
      · intro y _
        let s_y : F := ∑ j : Fin n', (y j) ^ (p ^ a)
        let x : Fin n → F := fun v =>
          if hv0 : v.val = 0 then epow.symm (-s_y) else y ⟨v.val - 1, by omega⟩
        refine ⟨x, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · dsimp only [P]
          simp only [map_sum, map_pow, eval_X]
          rw [← Finset.add_sum_erase _ _ (mem_univ v₀)]
          have hx0 : x v₀ ^ (p ^ a) = -s_y := by
            have : x v₀ = epow.symm (-s_y) := dite_eq_left rfl
            rw [this]
            exact epow.apply_symm_apply (-s_y)
          have hrest : ∑ v ∈ univ.erase v₀, x v ^ (p ^ a) = s_y := by
            dsimp only [s_y]
            refine Finset.sum_bij (fun v hv => ⟨v.val - 1, by
              have hv0 : v.val ≠ 0 := fun h0 => (Finset.ne_of_mem_erase hv) (Fin.ext h0)
              omega⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact mem_univ _
            · intro v₁ hv₁ v₂ hv₂ h
              have h1 : v₁.val ≠ 0 := fun h0 => (Finset.ne_of_mem_erase hv₁) (Fin.ext h0)
              have h2 : v₂.val ≠ 0 := fun h0 => (Finset.ne_of_mem_erase hv₂) (Fin.ext h0)
              have hval := congrArg Fin.val h
              dsimp only at hval
              ext; omega
            · intro j _
              refine ⟨⟨j.val + 1, by omega⟩,
                mem_erase.mpr ⟨fun h0 => by have := congrArg Fin.val h0; dsimp [v₀] at this; omega,
                  mem_univ _⟩, ?_⟩
              ext; dsimp
            · intro v hv
              have hv0 : v.val ≠ 0 := fun h0 => (Finset.ne_of_mem_erase hv) (Fin.ext h0)
              dsimp only [x]
              rw [dite_eq_right hv0]
          rw [hx0, hrest, neg_add_cancel]
        · funext j
          dsimp only [x]
          rw [dite_eq_right (by omega : ¬(j.val + 1 = 0))]
          exact congrArg y rfl
    rw [hbij, card_univ, Fintype.card_fun, Fintype.card_fin]
  exact ⟨P, hdeg, hwt, hkatz0, hncard⟩

/-- **Bidirectional strict separation (Ax–Katz strictly beats Moreno–Moreno over every extension
field `f ≥ 2`):** for every finite field `F` with `|F| = p ^ f` and `2 ≤ f`, there exists a
homogeneous quadratic norm form `P : MvPolynomial (Fin 3) F` with `totalDegree = 2` and
`pWeightDegree p P = 2` whose exact zero count is `p ^ f` (matching Ax–Katz's `v_p ≥ f`, strictly
exceeding Moreno–Moreno's `(f + 1) / 2 < f`). -/
theorem exists_norm_katz_beats_morenoMoreno (F : Type u) [Field F] [Fintype F]
    {p f : ℕ} [Fact p.Prime] (hcard : Fintype.card F = p ^ f) (hf : 2 ≤ f) :
    ∃ P : MvPolynomial (Fin 3) F,
      P.totalDegree = 2 ∧
      pWeightDegree p P = 2 ∧
      (f * (3 - 2) + 2 - 1) / 2 < f ∧
      Set.ncard {x : Fin 3 → F | eval x P = 0} = p ^ f := by
  classical
  have hp : p.Prime := Fact.out
  have : CharP F p := charP_of_card_eq_prime_pow F hcard
  let : Algebra (ZMod p) F := ZMod.algebra F p
  let K := GaloisField p f
  let : Fintype K := Fintype.ofFinite K
  let e : F ≃+* K := (GaloisField.algEquivGaloisFieldOfFintype p f hcard).toRingEquiv
  obtain ⟨N_2, hN2_deg, hN2_zero, _⟩ :=
    exists_normPoly_galoisField p f 2 (by omega) (by omega)
  let P_K : MvPolynomial (Fin 3) K := MvPolynomial.rename (Fin.castAdd 1) N_2
  let P : MvPolynomial (Fin 3) F := P_K.map e.symm.toRingHom
  have hdeg_le2 : P.totalDegree ≤ 2 :=
    (totalDegree_map_ringEquiv e.symm P_K).le.trans
      ((MvPolynomial.totalDegree_rename_le _ _).trans hN2_deg)
  have hncard : Set.ncard {x : Fin 3 → F | eval x P = 0} = p ^ f := by
    have hcongr := common_zeros_congr_ringEquiv e.symm (fun _ : Fin 1 => P_K)
    have hsF : {x : Fin 3 → F | ∀ _i : Fin 1, eval x P = 0} = {x : Fin 3 → F | eval x P = 0} := by
      ext x; simp
    have hsK : {y : Fin 3 → K | ∀ _i : Fin 1, eval y P_K = 0} =
        {y : Fin 3 → K | eval y P_K = 0} := by ext y; simp
    dsimp only [P] at hsF
    rw [hsF, hsK] at hcongr
    rw [← hcongr]
    let sZ := univ.filter fun y : Fin 3 → K => eval y P_K = 0
    have hsZ : ({y : Fin 3 → K | eval y P_K = 0} : Set _) = ↑sZ := by ext y; simp [sZ]
    rw [hsZ, Set.ncard_coe_finset]
    have hbij : sZ.card = (univ : Finset K).card := by
      refine Finset.card_bij (fun y _ => y 2) ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro y₁ hy₁ y₂ hy₂ h2
        have h0₁ := (mem_filter.mp hy₁).right
        have h0₂ := (mem_filter.mp hy₂).right
        dsimp only [P_K] at h0₁ h0₂
        rw [MvPolynomial.eval_rename, hN2_zero] at h0₁ h0₂
        funext v
        fin_cases v
        · exact (congrFun h0₁ 0).trans (congrFun h0₂ 0).symm
        · exact (congrFun h0₁ 1).trans (congrFun h0₂ 1).symm
        · exact h2
      · intro a _
        let y : Fin 3 → K := fun v => if v = 2 then a else 0
        refine ⟨y, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp [y]⟩
        dsimp only [P_K]
        rw [MvPolynomial.eval_rename, hN2_zero]
        funext j
        fin_cases j <;> simp [y]
    rw [hbij, card_univ, (Fintype.card_congr e.toEquiv).symm.trans hcard]
  have hwt_ge2 : 2 ≤ pWeightDegree p P := by
    by_contra hlt2
    have hle1 : pWeightDegree p P ≤ 1 := by omega
    have hdvd := prime_pow_dvd_ncard_common_zeros_of_pWeightDegree_le F hcard
      (n := 3) (r := 1) (W := 1) le_rfl (fun _ => P) (fun _ => 1) (fun _ => hle1) (fun _ => le_rfl)
    have hs : {x : Fin 3 → F | ∀ _i : Fin 1, eval x P = 0} = {x : Fin 3 → F | eval x P = 0} := by
      ext x; simp
    rw [hs, hncard] at hdvd
    simp only [sum_const, card_fin, smul_eq_mul, mul_one, Nat.add_sub_cancel, Nat.div_one] at hdvd
    have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
    omega
  have hwt_le_deg : pWeightDegree p P ≤ P.totalDegree := pWeightDegree_le_totalDegree hp.two_le P
  exact ⟨P, by omega, by omega, by omega, hncard⟩

/-! ### Kasami–Lin–Peterson (1968) exact `q`-ary Reed–Muller weight & Warning's second theorem -/

/-- The Kasami–Lin–Peterson minimum nonzero weight of a degree-`≤ d` polynomial in `n` variables
over a `q`-element finite field: `(q - d % (q - 1)) * q ^ (n - 1 - d / (q - 1))` for
`d < n * (q - 1)`, and `1` for `n * (q - 1) ≤ d`. -/
@[expose] def kasamiLinPetersonWeight (q n d : ℕ) : ℕ :=
  if n * (q - 1) ≤ d then 1
  else (q - d % (q - 1)) * q ^ (n - 1 - d / (q - 1))

private theorem kasamiLinPetersonWeight_pos {q : ℕ} (hq : 2 ≤ q) (n d : ℕ) :
    1 ≤ kasamiLinPetersonWeight q n d := by
  dsimp only [kasamiLinPetersonWeight]
  split_ifs with h
  · exact le_rfl
  · set s := d % (q - 1)
    have hmod : s < q - 1 := Nat.mod_lt d (by omega)
    have h1 : 1 ≤ q - s := by omega
    have h2 : 1 ≤ q ^ (n - 1 - d / (q - 1)) := Nat.one_le_pow _ q (by omega)
    exact le_trans (by simp) (Nat.mul_le_mul h1 h2)

/-- Core arithmetic step in Kasami–Lin–Peterson's induction on `n`. -/
private theorem kasamiLinPetersonWeight_step_le {q n d k : ℕ} (hq : 2 ≤ q)
    (hk_d : k ≤ d) (hk_q : k ≤ q - 1) :
    kasamiLinPetersonWeight q (n + 1) d ≤
      (q - k) * kasamiLinPetersonWeight q n (d - k) := by
  by_cases htop : (n + 1) * (q - 1) ≤ d
  · dsimp only [kasamiLinPetersonWeight]
    rw [ite_eq_left htop]
    have h1 : 1 ≤ q - k := by omega
    exact le_trans (by simp) (Nat.mul_le_mul h1 (kasamiLinPetersonWeight_pos hq n (d - k)))
  · have hlt : d < (n + 1) * (q - 1) := by omega
    have hq1_pos : 0 < q - 1 := by omega
    set t := d / (q - 1)
    set s := d % (q - 1)
    have hs_lt : s < q - 1 := Nat.mod_lt d hq1_pos
    have hd_decomp : t * (q - 1) + s = d := by
      have hdm := Nat.div_add_mod d (q - 1)
      change (q - 1) * t + s = d at hdm
      rwa [mul_comm] at hdm
    have ht_le_n : t ≤ n := by
      by_contra hgt
      have : n + 1 ≤ t := by omega
      have : (n + 1) * (q - 1) ≤ t * (q - 1) := Nat.mul_le_mul_right (q - 1) this
      omega
    have hrhs_eq : kasamiLinPetersonWeight q (n + 1) d = (q - s) * q ^ (n - t) := by
      dsimp only [kasamiLinPetersonWeight]
      rw [ite_eq_right htop, show n + 1 - 1 - t = n - t by omega]
    rw [hrhs_eq]
    by_cases hks : k ≤ s
    · -- Subcase A: `k ≤ s`, so `d - k = t * (q - 1) + (s - k)`.
      have hdk_eq : d - k = (s - k) + t * (q - 1) := by omega
      have hsk_lt : s - k < q - 1 := by omega
      by_cases htn : t = n
      · subst htn
        have hge_nk : t * (q - 1) ≤ d - k := by omega
        have hklp1 : kasamiLinPetersonWeight q t (d - k) = 1 := by
          dsimp only [kasamiLinPetersonWeight]; exact ite_eq_left hge_nk
        rw [hklp1, Nat.sub_self, pow_zero, mul_one, mul_one]
        omega
      · have ht_lt_n : t < n := by omega
        have hdk_lt : ¬(n * (q - 1) ≤ d - k) := by
          have : t + 1 ≤ n := by omega
          have hmul_le : (t + 1) * (q - 1) ≤ n * (q - 1) := Nat.mul_le_mul_right _ this
          rw [add_mul, one_mul] at hmul_le
          omega
        have hdiv_dk : (d - k) / (q - 1) = t := by
          rw [hdk_eq, Nat.add_mul_div_right _ _ hq1_pos, Nat.div_eq_of_lt hsk_lt, zero_add]
        have hmod_dk : (d - k) % (q - 1) = s - k := by
          rw [hdk_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsk_lt]
        have hklp_dk : kasamiLinPetersonWeight q n (d - k) =
            (q - (s - k)) * q ^ (n - 1 - t) := by
          dsimp only [kasamiLinPetersonWeight]
          rw [ite_eq_right hdk_lt, hdiv_dk, hmod_dk]
        rw [hklp_dk, show n - t = 1 + (n - 1 - t) by omega, pow_add, pow_one, ← mul_assoc,
          ← mul_assoc]
        refine Nat.mul_le_mul_right _ ?_
        have h_z : ((q - s : ℕ) : ℤ) * (q : ℤ) ≤
            ((q - k : ℕ) : ℤ) * ((q - (s - k) : ℕ) : ℤ) := by
          have h1 : ((q - s : ℕ) : ℤ) = (q : ℤ) - s := Int.ofNat_sub (by omega)
          have h2 : ((q - k : ℕ) : ℤ) = (q : ℤ) - k := Int.ofNat_sub (by omega)
          have h3 : ((q - (s - k) : ℕ) : ℤ) = (q : ℤ) - s + k := by
            have ha := Int.ofNat_sub (by omega : s - k ≤ q)
            have hb := Int.ofNat_sub hks
            omega
          rw [h1, h2, h3]
          have hk0 : (0 : ℤ) ≤ k := Nat.cast_nonneg k
          have hsk0 : (0 : ℤ) ≤ (s : ℤ) - k := by omega
          nlinarith
        exact_mod_cast h_z
    · -- Subcase B: `s < k ≤ q - 1`, so `1 ≤ t` and `d - k = (t - 1) * (q - 1) + (q - 1 + s - k)`.
      have ht_ge1 : 1 ≤ t := by
        by_contra ht0
        have ht_zero : t = 0 := Nat.eq_zero_of_not_pos ht0
        rw [ht_zero, zero_mul, zero_add] at hd_decomp
        omega
      let r' := q - 1 + s - k
      have hr'_lt : r' < q - 1 := by dsimp only [r']; omega
      have ht_split : t * (q - 1) = (q - 1) + (t - 1) * (q - 1) := by
        conv_lhs => rw [show t = 1 + (t - 1) by omega, add_mul, one_mul]
      have hdk_eq : d - k = r' + (t - 1) * (q - 1) := by dsimp only [r']; omega
      have hdk_lt : ¬(n * (q - 1) ≤ d - k) := by
        have : t * (q - 1) ≤ n * (q - 1) := Nat.mul_le_mul_right _ ht_le_n
        dsimp only [r'] at hdk_eq ⊢
        omega
      have hdiv_dk : (d - k) / (q - 1) = t - 1 := by
        rw [hdk_eq, Nat.add_mul_div_right _ _ hq1_pos, Nat.div_eq_of_lt hr'_lt, zero_add]
      have hmod_dk : (d - k) % (q - 1) = r' := by
        rw [hdk_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr'_lt]
      have hklp_dk : kasamiLinPetersonWeight q n (d - k) = (q - r') * q ^ (n - t) := by
        dsimp only [kasamiLinPetersonWeight]
        rw [ite_eq_right hdk_lt, hdiv_dk, hmod_dk, show n - 1 - (t - 1) = n - t by omega]
      rw [hklp_dk, ← mul_assoc]
      refine Nat.mul_le_mul_right _ ?_
      have hqr' : q - r' = k - s + 1 := by dsimp only [r']; omega
      rw [hqr']
      have h_z : ((q - s : ℕ) : ℤ) ≤ ((q - k : ℕ) : ℤ) * ((k - s + 1 : ℕ) : ℤ) := by
        have h1 : ((q - s : ℕ) : ℤ) = (q : ℤ) - s := Int.ofNat_sub (by omega)
        have h2 : ((q - k : ℕ) : ℤ) = (q : ℤ) - k := Int.ofNat_sub (by omega)
        have h3 : ((k - s + 1 : ℕ) : ℤ) = (k : ℤ) - s + 1 := by
          push_cast; rw [Int.ofNat_sub (by omega : s ≤ k)]
        rw [h1, h2, h3]
        have hqk1 : (0 : ℤ) ≤ (q : ℤ) - 1 - k := by omega
        have hks1 : (0 : ℤ) ≤ (k : ℤ) - s := by omega
        nlinarith
      exact_mod_cast h_z

/-- **Kasami–Lin–Peterson theorem (1968), lower bound:** over every finite field `F`, every
polynomial `P : MvPolynomial (Fin n) F` of total degree at most `d` that is not identically zero on
`Fⁿ` is nonzero at least `kasamiLinPetersonWeight (Fintype.card F) n d` times. -/
theorem kasamiLinPetersonWeight_le_ncard_eval_ne_zero (F : Type u) [Field F] [Fintype F]
    {n d : ℕ} (P : MvPolynomial (Fin n) F) (hdeg : P.totalDegree ≤ d)
    (hne : ∃ x : Fin n → F, eval x P ≠ 0) :
    kasamiLinPetersonWeight (Fintype.card F) n d ≤
      Set.ncard {x : Fin n → F | eval x P ≠ 0} := by
  classical
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq1_pos : 1 ≤ q - 1 := by omega
  -- Step 1: Exponent reduction modulo `X v ^ q - X v` via `redExp q`.
  let redMonom {m_vars : ℕ} (m : Fin m_vars →₀ ℕ) : Fin m_vars →₀ ℕ :=
    m.mapRange (redExp q) (redExp_zero q)
  let redPoly {m_vars : ℕ} (R : MvPolynomial (Fin m_vars) F) : MvPolynomial (Fin m_vars) F :=
    ∑ m ∈ R.support, monomial (redMonom m) (R.coeff m)
  have hred_eval : ∀ {m_vars : ℕ} (R : MvPolynomial (Fin m_vars) F) (x : Fin m_vars → F),
      eval x (redPoly R) = eval x R := by
    intro m_vars R x
    dsimp only [redPoly]
    rw [map_sum]
    conv_rhs => rw [R.as_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
    congr 1
    rw [Finsupp.prod_of_support_subset _ (Finsupp.support_mapRange) _ (fun _ _ => pow_zero _),
      Finsupp.prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    exact pow_redExp_eq (x v) (m v)
  have hred_deg : ∀ {m_vars : ℕ} (R : MvPolynomial (Fin m_vars) F),
      (redPoly R).totalDegree ≤ R.totalDegree := by
    intro m_vars R
    refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
    refine (MvPolynomial.totalDegree_monomial_le (redMonom m) (R.coeff m)).trans ?_
    refine le_trans ?_ (MvPolynomial.le_totalDegree hm)
    rw [Finsupp.sum_of_support_subset _ (Finsupp.support_mapRange) _ (fun _ _ => rfl),
      Finsupp.sum]
    refine Finset.sum_le_sum fun v _ => ?_
    dsimp only [id, redMonom, Finsupp.mapRange_apply, redExp]
    split_ifs with hv0
    · omega
    · have := Nat.mod_le (m v - 1) (q - 1); omega
  have hred_degOf : ∀ {m_vars : ℕ} (R : MvPolynomial (Fin m_vars) F) (i : Fin m_vars),
      (redPoly R).degreeOf i ≤ q - 1 := by
    intro m_vars R i
    rw [MvPolynomial.degreeOf_eq_sup]
    refine Finset.sup_le fun m' hm' => ?_
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm'
    obtain ⟨m, _, hm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm'
    rw [MvPolynomial.coeff_monomial] at hm_ne
    by_cases heq : redMonom m = m'
    · rw [← heq]
      dsimp only [redMonom, Finsupp.mapRange_apply]
      exact redExp_le (by omega : 1 < q)
    · rw [ite_eq_right heq] at hm_ne; exact absurd rfl hm_ne
  -- Step 2: Induct on `n` for reduced polynomials (`∀ i, R.degreeOf i ≤ q - 1`).
  have hind : ∀ (m_vars d' : ℕ) (R : MvPolynomial (Fin m_vars) F),
      R.totalDegree ≤ d' →
      (∀ i : Fin m_vars, R.degreeOf i ≤ q - 1) →
      (∃ x : Fin m_vars → F, eval x R ≠ 0) →
      kasamiLinPetersonWeight q m_vars d' ≤
        (univ.filter fun x : Fin m_vars → F => eval x R ≠ 0).card := by
    intro m_vars
    induction m_vars with
    | zero =>
      intro d' R _ _ ⟨x₀, hx₀⟩
      have hklp0 : kasamiLinPetersonWeight q 0 d' = 1 := by
        dsimp only [kasamiLinPetersonWeight]; simp
      rw [hklp0]
      exact Finset.card_pos.mpr ⟨x₀, mem_filter.mpr ⟨mem_univ _, hx₀⟩⟩
    | succ m_vars ih =>
      intro d' R hR_deg hR_degOf ⟨x₀, hx₀⟩
      have hR_ne : R ≠ 0 := fun h0 => hx₀ (by rw [h0, map_zero])
      have hsupp_ne : R.support.Nonempty := MvPolynomial.support_nonempty.mpr hR_ne
      set k := R.degreeOf 0
      have hk_q : k ≤ q - 1 := hR_degOf 0
      obtain ⟨m_max, hm_max_mem, hm_max_eq⟩ : ∃ m_max ∈ R.support, k = m_max 0 := by
        have hsup := MvPolynomial.degreeOf_eq_sup (0 : Fin (m_vars + 1)) R
        obtain ⟨m_max, hm_mem, hm_eq⟩ := Finset.exists_mem_eq_sup R.support hsupp_ne (fun m => m 0)
        exact ⟨m_max, hm_mem, hsup.trans hm_eq⟩
      have hk_d : k ≤ d' := by
        calc k = m_max 0 := hm_max_eq
          _ ≤ m_max.sum (fun _ e => e) := by
            by_cases hk0 : m_max 0 = 0
            · rw [hk0]; exact Nat.zero_le _
            · exact Finset.single_le_sum (f := fun v => m_max v) (fun _ _ => Nat.zero_le _)
                (Finsupp.mem_support_iff.mpr hk0)
          _ ≤ R.totalDegree := MvPolynomial.le_totalDegree hm_max_mem
          _ ≤ d' := hR_deg
      -- Slice `R` by the exponent `j = m 0` of variable `0`.
      let tailMonom (m : Fin (m_vars + 1) →₀ ℕ) : Fin m_vars →₀ ℕ :=
        m.comapDomain Fin.succ (Fin.succ_injective m_vars).injOn
      have htail_inj : ∀ {m₁ m₂ : Fin (m_vars + 1) →₀ ℕ},
          m₁ 0 = m₂ 0 → tailMonom m₁ = tailMonom m₂ → m₁ = m₂ := by
        intro m₁ m₂ h0 ht
        ext v
        refine Fin.cases h0 (fun j => ?_) v
        exact Finsupp.ext_iff.mp ht j
      let Q (j : ℕ) : MvPolynomial (Fin m_vars) F :=
        ∑ m ∈ R.support.filter (fun m => m 0 = j), monomial (tailMonom m) (R.coeff m)
      have hQ_coeff : ∀ (j : ℕ) (m : Fin (m_vars + 1) →₀ ℕ),
          m ∈ R.support → m 0 = j → (Q j).coeff (tailMonom m) = R.coeff m := by
        intro j m hm hj
        dsimp only [Q]
        rw [MvPolynomial.coeff_sum, Finset.sum_eq_single m]
        · simp [MvPolynomial.coeff_monomial]
        · intro m' hm' hne
          rw [MvPolynomial.coeff_monomial, ite_eq_right]
          intro heq
          exact hne (htail_inj ((mem_filter.mp hm').right.trans hj.symm) heq)
        · intro hnot
          exact absurd (mem_filter.mpr ⟨hm, hj⟩) hnot
      have hQk_ne : Q k ≠ 0 := by
        intro h0
        have hc := hQ_coeff k m_max hm_max_mem hm_max_eq.symm
        rw [h0] at hc
        simp only [AddMonoidAlgebra.coeff_zero] at hc
        exact (MvPolynomial.mem_support_iff.mp hm_max_mem) hc.symm
      have hQk_supp : ∀ m' ∈ (Q k).support,
          ∃ m ∈ R.support, m 0 = k ∧ tailMonom m = m' := by
        intro m' hm'
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm'
        obtain ⟨m, hm_f, hm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm'
        rw [MvPolynomial.coeff_monomial] at hm_ne
        by_cases heq : tailMonom m = m'
        · exact ⟨m, (mem_filter.mp hm_f).left, (mem_filter.mp hm_f).right, heq⟩
        · rw [ite_eq_right heq] at hm_ne; exact absurd rfl hm_ne
      have hQk_deg : (Q k).totalDegree ≤ d' - k := by
        rw [MvPolynomial.totalDegree]
        refine Finset.sup_le fun m' hm' => ?_
        obtain ⟨m, hm_mem, hm0, rfl⟩ := hQk_supp m' hm'
        have hsum_m : m 0 + (tailMonom m).sum (fun _ e => e) = m.sum (fun _ e => e) := by
          have h1 : m.sum (fun _ e => e) = ∑ v : Fin (m_vars + 1), m v :=
            Finsupp.sum_fintype m _ (fun _ => rfl)
          have h2 : (tailMonom m).sum (fun _ e => e) = ∑ j : Fin m_vars, m j.succ :=
            Finsupp.sum_fintype (tailMonom m) _ (fun _ => rfl)
          rw [h1, h2, Fin.sum_univ_succ]
        have hle_R := MvPolynomial.le_totalDegree hm_mem
        omega
      have hQk_degOf : ∀ i : Fin m_vars, (Q k).degreeOf i ≤ q - 1 := by
        intro i
        rw [MvPolynomial.degreeOf_eq_sup]
        refine Finset.sup_le fun m' hm' => ?_
        obtain ⟨m, hm_mem, _, rfl⟩ := hQk_supp m' hm'
        have hle_i : m i.succ ≤ R.degreeOf i.succ := by
          rw [MvPolynomial.degreeOf_eq_sup]
          exact Finset.le_sup (f := fun u => u i.succ) hm_mem
        exact hle_i.trans (hR_degOf i.succ)
      -- By Combinatorial Nullstellensatz, `Q k` does not vanish identically on `F^m_vars`.
      have hQk_nz : ∃ y : Fin m_vars → F, eval y (Q k) ≠ 0 := by
        by_contra hall0
        push Not at hall0
        apply hQk_ne
        refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset (Q k) (fun _ => univ)
          (fun i => ?_) (fun y _ => hall0 y)
        rw [card_univ]
        exact (hQk_degOf i).trans_lt (by omega : q - 1 < q)
      -- Decompose `eval (Fin.cons a y) R` as a univariate polynomial in `a` of degree `≤ k`.
      have heval_cons : ∀ (a : F) (y : Fin m_vars → F),
          eval (Fin.cons a y) R = ∑ j ∈ range (k + 1), eval y (Q j) * a ^ j := by
        intro a y
        conv_lhs => rw [R.as_sum, map_sum]
        have hpart : R.support = (range (k + 1)).biUnion
            (fun j => R.support.filter fun m => m 0 = j) := by
          ext m
          simp only [mem_biUnion, mem_range, mem_filter]
          constructor
          · intro hm
            have hm0_le : m 0 ≤ k := by
              dsimp only [k]
              rw [MvPolynomial.degreeOf_eq_sup]
              exact Finset.le_sup (f := fun u => u 0) hm
            exact ⟨m 0, by omega, hm, rfl⟩
          · rintro ⟨_, _, hm, _⟩; exact hm
        conv_lhs => rw [hpart]
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [Q]
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hm0 : m 0 = j := (mem_filter.mp hm).right
          rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, mul_assoc]
          congr 1
          let xy : Fin (m_vars + 1) → F := Fin.cons a y
          have hp1 : (m.prod fun v e => (xy v) ^ e) =
              ∏ v : Fin (m_vars + 1), (xy v) ^ m v :=
            Finsupp.prod_fintype m (fun v e => (xy v) ^ e) (fun _ => pow_zero _)
          have hp2 : ((tailMonom m).prod fun i e => (y i) ^ e) =
              ∏ i : Fin m_vars, (y i) ^ m i.succ :=
            Finsupp.prod_fintype (tailMonom m) (fun i e => (y i) ^ e) (fun _ => pow_zero _)
          change (m.prod fun v e => (xy v) ^ e) = _
          rw [hp1, hp2, Fin.prod_univ_succ]
          dsimp only [xy]
          rw [Fin.cons_zero, hm0, mul_comm]
          simp only [Fin.cons_succ]
        · intro j₁ _ j₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro m h₁ h₂
          exact hne ((mem_filter.mp h₁).right.symm.trans (mem_filter.mp h₂).right)
      -- Count nonzeros fiberwise over `U := {y | eval y (Q k) ≠ 0}`.
      let U := univ.filter fun y : Fin m_vars → F => eval y (Q k) ≠ 0
      have hU_card : kasamiLinPetersonWeight q m_vars (d' - k) ≤ U.card :=
        ih (d' - k) (Q k) hQk_deg hQk_degOf hQk_nz
      have hfiber_ge : ∀ y ∈ U,
          q - k ≤ (univ.filter fun a : F => eval (Fin.cons a y) R ≠ 0).card := by
        intro y hy
        have hy_nz : eval y (Q k) ≠ 0 := (mem_filter.mp hy).right
        let g : Polynomial F :=
          ∑ j ∈ range (k + 1), Polynomial.C (eval y (Q j)) * Polynomial.X ^ j
        have hg_eval : ∀ a : F, g.eval a = eval (Fin.cons a y) R := fun a => by
          rw [heval_cons]
          dsimp only [g]
          rw [Polynomial.eval_finsetSum]
          exact Finset.sum_congr rfl fun j _ => by simp
        have hg_coeff_k : g.coeff k = eval y (Q k) := by
          dsimp only [g]
          rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
          · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
          · intro j _ hne
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (Ne.symm hne),
              mul_zero]
          · intro hnot; exact absurd (mem_range.mpr (Nat.lt_succ_self k)) hnot
        have hg_ne : g ≠ 0 := fun h0 => hy_nz (by rw [← hg_coeff_k, h0, Polynomial.coeff_zero])
        have hg_deg : g.natDegree ≤ k := by
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
          exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.mp hj; omega)
        have hzero_le : (univ.filter fun a : F => eval (Fin.cons a y) R = 0).card ≤ k := by
          have heq_f : (univ.filter fun a : F => eval (Fin.cons a y) R = 0) =
              (univ.filter fun a : F => g.eval a = 0) := by
            ext a; simp [hg_eval]
          rw [heq_f]
          exact (card_filter_eval_eq_zero_le_natDegree g hg_ne).trans hg_deg
        have hpart_a : (univ.filter fun a : F => eval (Fin.cons a y) R = 0).card +
            (univ.filter fun a : F => eval (Fin.cons a y) R ≠ 0).card = q := by
          have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset F))
            (fun a => eval (Fin.cons a y) R = 0)
          rwa [card_univ] at h
        omega
      have htotal_ge : (q - k) * U.card ≤
          (univ.filter fun x : Fin (m_vars + 1) → F => eval x R ≠ 0).card := by
        let S_sig := U.sigma fun y => univ.filter fun a : F => eval (Fin.cons a y) R ≠ 0
        have hsig_le : S_sig.card ≤
            (univ.filter fun x : Fin (m_vars + 1) → F => eval x R ≠ 0).card := by
          refine Finset.card_le_card_of_injOn (fun ya => Fin.cons ya.snd ya.fst) ?_ ?_
          · rintro ⟨y, a⟩ hya
            exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_sigma.mp hya).right).right⟩
          · rintro ⟨y₁, a₁⟩ _ ⟨y₂, a₂⟩ _ h
            have ha : a₁ = a₂ := by simpa using congrFun h 0
            have hy : y₁ = y₂ := funext fun j => by simpa using congrFun h j.succ
            exact Sigma.ext hy (heq_of_eq ha)
        have hsig_ge : (q - k) * U.card ≤ S_sig.card := by
          rw [Finset.card_sigma]
          calc (q - k) * U.card = ∑ _y ∈ U, (q - k) := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ y ∈ U, (univ.filter fun a : F => eval (Fin.cons a y) R ≠ 0).card :=
              Finset.sum_le_sum hfiber_ge
        exact hsig_ge.trans hsig_le
      calc kasamiLinPetersonWeight q (m_vars + 1) d'
          ≤ (q - k) * kasamiLinPetersonWeight q m_vars (d' - k) :=
            kasamiLinPetersonWeight_step_le hq2 hk_d hk_q
        _ ≤ (q - k) * U.card := Nat.mul_le_mul_left (q - k) hU_card
        _ ≤ (univ.filter fun x : Fin (m_vars + 1) → F => eval x R ≠ 0).card := htotal_ge
  -- Step 3: Conclude for `P` via `redPoly P`.
  obtain ⟨x₀, hx₀⟩ := hne
  have h1 := hind n d (redPoly P) ((hred_deg P).trans hdeg) (hred_degOf P)
    ⟨x₀, by rwa [hred_eval]⟩
  have hset : ({x : Fin n → F | eval x P ≠ 0} : Set _) =
      ↑(univ.filter fun x : Fin n → F => eval x (redPoly P) ≠ 0) := by
    ext x; simp [hred_eval]
  rw [hset, Set.ncard_coe_finset]
  exact h1

/-- **Kasami–Lin–Peterson theorem (1968), unit-exact attainment:** for every finite field `F` and
all `n d : ℕ`, there exists `P : MvPolynomial (Fin n) F` with `P.totalDegree ≤ d` attaining exact
Hamming weight `kasamiLinPetersonWeight (Fintype.card F) n d`. -/
theorem exists_ncard_eval_ne_zero_eq_kasamiLinPetersonWeight (F : Type u) [Field F] [Fintype F]
    (n d : ℕ) :
    ∃ P : MvPolynomial (Fin n) F,
      P.totalDegree ≤ d ∧
      Set.ncard {x : Fin n → F | eval x P ≠ 0} =
        kasamiLinPetersonWeight (Fintype.card F) n d := by
  classical
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have h1_sub_deg : ∀ {m_vars : ℕ} (v : Fin m_vars),
      (1 - (X v : MvPolynomial (Fin m_vars) F) ^ (q - 1)).totalDegree ≤ q - 1 := by
    intro m_vars v
    refine (MvPolynomial.totalDegree_sub _ _).trans (Nat.max_le.mpr ⟨?_, ?_⟩)
    · rw [← C_1, MvPolynomial.totalDegree_C]; exact Nat.zero_le _
    · rw [MvPolynomial.totalDegree_X_pow]
  by_cases htop : n * (q - 1) ≤ d
  · -- Case 1: `n * (q - 1) ≤ d`, indicator of `0` has Hamming weight `1`.
    let P : MvPolynomial (Fin n) F := ∏ v : Fin n, (1 - (X v) ^ (q - 1))
    have hP_deg : P.totalDegree ≤ d := by
      have h1 : P.totalDegree ≤ ∑ _v : Fin n, (q - 1) :=
        (MvPolynomial.totalDegree_finsetProd univ _).trans
          (Finset.sum_le_sum fun v _ => h1_sub_deg v)
      rw [sum_const, card_fin, smul_eq_mul] at h1
      exact h1.trans htop
    have hP_nz : ∀ x : Fin n → F, eval x P ≠ 0 ↔ x = 0 := by
      intro x
      dsimp only [P]
      rw [map_prod]
      constructor
      · intro hnz
        funext v
        by_contra hxv
        have hpow1 : (x v) ^ (q - 1) = 1 := FiniteField.pow_card_sub_one_eq_one (x v) hxv
        have hfac0 : eval x (1 - (X v) ^ (q - 1)) = 0 := by
          rw [map_sub, map_one, map_pow, eval_X, hpow1, sub_self]
        exact hnz (Finset.prod_eq_zero (mem_univ v) hfac0)
      · rintro rfl
        have h1 : (∏ v : Fin n, eval (0 : Fin n → F) (1 - (X v) ^ (q - 1))) = 1 := by
          refine Finset.prod_eq_one fun v _ => ?_
          rw [map_sub, map_one, map_pow, eval_X, Pi.zero_apply, zero_pow (by omega), sub_zero]
        rw [h1]
        exact one_ne_zero
    have hncard : Set.ncard {x : Fin n → F | eval x P ≠ 0} = 1 := by
      have hs : ({x : Fin n → F | eval x P ≠ 0} : Set _) = {0} := by ext x; simp [hP_nz]
      rw [hs, Set.ncard_singleton]
    refine ⟨P, hP_deg, ?_⟩
    dsimp only [kasamiLinPetersonWeight]
    rw [ite_eq_left htop, hncard]
  · -- Case 2: `d < n * (q - 1)`.
    have hlt : d < n * (q - 1) := by omega
    have hq1_pos : 0 < q - 1 := by omega
    set t := d / (q - 1)
    set s := d % (q - 1)
    have hs_lt : s < q - 1 := Nat.mod_lt d hq1_pos
    have hd_eq : t * (q - 1) + s = d := by
      have hdm := Nat.div_add_mod d (q - 1)
      change (q - 1) * t + s = d at hdm
      rwa [mul_comm] at hdm
    have ht_lt : t < n := by
      by_contra hge
      have : n * (q - 1) ≤ t * (q - 1) := Nat.mul_le_mul_right _ (by omega : n ≤ t)
      omega
    obtain ⟨S₀, _, hS₀_card⟩ :=
      Finset.exists_subset_card_eq (s := (univ : Finset F)) (by rw [card_univ]; omega : s ≤ #univ)
    let v_t : Fin n := ⟨t, ht_lt⟩
    let P₁ : MvPolynomial (Fin n) F :=
      ∏ i : Fin t, (1 - (X ⟨i.val, i.isLt.trans ht_lt⟩) ^ (q - 1))
    let P₂ : MvPolynomial (Fin n) F := ∏ a ∈ S₀, (X v_t - C a)
    let P : MvPolynomial (Fin n) F := P₁ * P₂
    have hP_deg : P.totalDegree ≤ d := by
      have h1 : P₁.totalDegree ≤ t * (q - 1) := by
        have hp1 : P₁.totalDegree ≤ ∑ _i : Fin t, (q - 1) :=
          (MvPolynomial.totalDegree_finsetProd univ _).trans
            (Finset.sum_le_sum fun i _ => h1_sub_deg ⟨i.val, i.isLt.trans ht_lt⟩)
        simpa using hp1
      have h2 : P₂.totalDegree ≤ s := by
        have hp2 : P₂.totalDegree ≤ ∑ _a ∈ S₀, 1 := by
          refine (MvPolynomial.totalDegree_finsetProd S₀ _).trans (Finset.sum_le_sum fun a _ => ?_)
          refine (MvPolynomial.totalDegree_sub _ _).trans (Nat.max_le.mpr ⟨?_, ?_⟩)
          · exact (MvPolynomial.totalDegree_X (R := F) v_t).le
          · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _
        simpa [hS₀_card] using hp2
      exact (MvPolynomial.totalDegree_mul P₁ P₂).trans (by omega)
    have hP_nz : ∀ x : Fin n → F,
        eval x P ≠ 0 ↔ (∀ i : Fin t, x ⟨i.val, i.isLt.trans ht_lt⟩ = 0) ∧ x v_t ∉ S₀ := by
      intro x
      dsimp only [P, P₁, P₂]
      rw [map_mul, mul_ne_zero_iff, map_prod, map_prod]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun i => ?_, fun hmem => ?_⟩
        · by_contra hxi
          have hp1 : (x ⟨i.val, i.isLt.trans ht_lt⟩) ^ (q - 1) = 1 :=
            FiniteField.pow_card_sub_one_eq_one _ hxi
          have hf0 : eval x (1 - (X ⟨i.val, i.isLt.trans ht_lt⟩) ^ (q - 1)) = 0 := by
            rw [map_sub, map_one, map_pow, eval_X, hp1, sub_self]
          exact h1 (Finset.prod_eq_zero (mem_univ i) hf0)
        · have hf0 : eval x (X v_t - C (x v_t)) = 0 := by
            rw [map_sub, eval_X, eval_C, sub_self]
          exact h2 (Finset.prod_eq_zero hmem hf0)
      · rintro ⟨hall0, hnotMem⟩
        refine ⟨?_, ?_⟩
        · have heq1 : (∏ i : Fin t,
              eval x (1 - (X ⟨i.val, i.isLt.trans ht_lt⟩) ^ (q - 1))) = 1 := by
            refine Finset.prod_eq_one fun i _ => ?_
            rw [map_sub, map_one, map_pow, eval_X, hall0 i, zero_pow hq1_pos.ne', sub_zero]
          rw [heq1]; exact one_ne_zero
        · rw [Finset.prod_ne_zero_iff]
          intro a ha
          rw [map_sub, eval_X, eval_C]
          exact sub_ne_zero.mpr fun heq => hnotMem (heq ▸ ha)
    have hncard : Set.ncard {x : Fin n → F | eval x P ≠ 0} =
        (q - s) * q ^ (n - 1 - t) := by
      let sNZ := univ.filter fun x : Fin n → F => eval x P ≠ 0
      have hsNZ : ({x : Fin n → F | eval x P ≠ 0} : Set _) = ↑sNZ := by ext x; simp [sNZ]
      rw [hsNZ, Set.ncard_coe_finset]
      let S_comp : Finset F := univ \ S₀
      have hS_comp_card : S_comp.card = q - s := by
        rw [Finset.card_sdiff_of_subset (subset_univ S₀), card_univ, hS₀_card]
      let m_rem := n - 1 - t
      have hbij : sNZ.card = (S_comp ×ˢ (univ : Finset (Fin m_rem → F))).card := by
        refine Finset.card_bij
          (fun x _ => (x v_t, fun j : Fin m_rem => x ⟨t + 1 + j.val, by
            have hj := j.isLt; dsimp [m_rem] at hj; omega⟩)) ?_ ?_ ?_
        · intro x hx
          have hx' := (hP_nz x).mp (mem_filter.mp hx).right
          exact mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hx'.right⟩, mem_univ _⟩
        · intro x₁ hx₁ x₂ hx₂ h
          have h₁ := (hP_nz x₁).mp (mem_filter.mp hx₁).right
          have h₂ := (hP_nz x₂).mp (mem_filter.mp hx₂).right
          have hfst := congrArg Prod.fst h
          have hsnd := congrArg Prod.snd h
          dsimp only at hfst hsnd
          funext v
          by_cases hv_lt : v.val < t
          · exact (h₁.left ⟨v.val, hv_lt⟩).trans (h₂.left ⟨v.val, hv_lt⟩).symm
          · by_cases hv_eq : v.val = t
            · have hveq : v = v_t := Fin.ext hv_eq
              rwa [hveq]
            · have hv_rem : v.val - (t + 1) < m_rem := by
                have := v.isLt; dsimp [m_rem]; omega
              have hj := congrFun hsnd ⟨v.val - (t + 1), hv_rem⟩
              simpa [show t + 1 + (v.val - (t + 1)) = v.val by omega] using hj
        · rintro ⟨a, y⟩ hay
          have ha_not : a ∉ S₀ := (mem_sdiff.mp (mem_product.mp hay).left).right
          let x : Fin n → F := fun v =>
            if hv_lt : v.val < t then 0
            else if hv_eq : v.val = t then a
            else y ⟨v.val - (t + 1), by have := v.isLt; dsimp [m_rem]; omega⟩
          refine ⟨x, mem_filter.mpr ⟨mem_univ _, (hP_nz x).mpr ⟨fun i => ?_, ?_⟩⟩, ?_⟩
          · dsimp only [x]; exact dite_eq_left i.isLt
          · dsimp only [x, v_t]
            rw [dite_eq_right (Nat.lt_irrefl t), dite_eq_left rfl]
            exact ha_not
          · refine Prod.ext ?_ ?_
            · dsimp only [x, v_t]
              rw [dite_eq_right (Nat.lt_irrefl t), dite_eq_left rfl]
            · funext j
              dsimp only [x]
              rw [dite_eq_right (by omega), dite_eq_right (by omega)]
              congr 1; ext; dsimp; omega
      rw [hbij, card_product, hS_comp_card, card_univ, Fintype.card_fun, Fintype.card_fin]
    refine ⟨P, hP_deg, ?_⟩
    dsimp only [kasamiLinPetersonWeight]
    rw [ite_eq_right htop, hncard]

/-- **Warning's second theorem (1935):** over every finite field `F`, if a system `P₁, …, Pᵣ` in
`n` variables with `(P i).totalDegree ≤ d i` has at least one common zero in `Fⁿ`, then it has at
least `Fintype.card F ^ (n - ∑ i, d i)` common zeros. -/
theorem card_pow_le_ncard_common_zeros (F : Type u) [Field F] [Fintype F]
    {n r : ℕ} (P : Fin r → MvPolynomial (Fin n) F) (d : Fin r → ℕ)
    (hdeg : ∀ i : Fin r, (P i).totalDegree ≤ d i)
    (hne : ∃ x : Fin n → F, ∀ i : Fin r, eval x (P i) = 0) :
    Fintype.card F ^ (n - ∑ i : Fin r, d i) ≤
      Set.ncard {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} := by
  classical
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq1_pos : 0 < q - 1 := by omega
  set S := ∑ i : Fin r, d i
  let Q : MvPolynomial (Fin n) F := ∏ i : Fin r, (1 - (P i) ^ (q - 1))
  have hQ_deg : Q.totalDegree ≤ S * (q - 1) := by
    have h1 : Q.totalDegree ≤ ∑ i : Fin r, d i * (q - 1) := by
      refine (MvPolynomial.totalDegree_finsetProd univ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (MvPolynomial.totalDegree_sub _ _).trans (Nat.max_le.mpr ⟨?_, ?_⟩)
      · rw [← C_1, MvPolynomial.totalDegree_C]; exact Nat.zero_le _
      · rw [mul_comm]
        exact (MvPolynomial.totalDegree_pow (P i) (q - 1)).trans (Nat.mul_le_mul_left _ (hdeg i))
    rwa [← Finset.sum_mul] at h1
  have hQ_iff : ∀ x : Fin n → F, eval x Q ≠ 0 ↔ ∀ i : Fin r, eval x (P i) = 0 := by
    intro x
    dsimp only [Q]
    rw [map_prod]
    constructor
    · intro hnz i
      by_contra hxi
      have hp1 : (eval x (P i)) ^ (q - 1) = 1 := FiniteField.pow_card_sub_one_eq_one _ hxi
      have hf0 : eval x (1 - (P i) ^ (q - 1)) = 0 := by
        rw [map_sub, map_one, map_pow, hp1, sub_self]
      exact hnz (Finset.prod_eq_zero (mem_univ i) hf0)
    · intro hall0
      have heq1 : (∏ i : Fin r, eval x (1 - (P i) ^ (q - 1))) = 1 := by
        refine Finset.prod_eq_one fun i _ => ?_
        rw [map_sub, map_one, map_pow, hall0 i, zero_pow hq1_pos.ne', sub_zero]
      rw [heq1]; exact one_ne_zero
  obtain ⟨x₀, hx₀⟩ := hne
  have hklp := kasamiLinPetersonWeight_le_ncard_eval_ne_zero F Q hQ_deg ⟨x₀, (hQ_iff x₀).mpr hx₀⟩
  have hset : {x : Fin n → F | eval x Q ≠ 0} = {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} := by
    ext x; simp [hQ_iff]
  rw [hset] at hklp
  have hklp_val : kasamiLinPetersonWeight q n (S * (q - 1)) = q ^ (n - S) := by
    dsimp only [kasamiLinPetersonWeight]
    by_cases hle : n ≤ S
    · rw [ite_eq_left (Nat.mul_le_mul_right (q - 1) hle), Nat.sub_eq_zero_of_le hle, pow_zero]
    · have hlt : ¬(n * (q - 1) ≤ S * (q - 1)) := by
        have : (S + 1) * (q - 1) ≤ n * (q - 1) := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      rw [ite_eq_right hlt, Nat.mul_mod_left, Nat.sub_zero, Nat.mul_div_cancel S hq1_pos,
        ← pow_succ', show n - 1 - S + 1 = n - S by omega]
  rwa [hklp_val] at hklp

end MorenoMorenoExtremalAndKLP

end Cslib.FieldTheory.Finite
