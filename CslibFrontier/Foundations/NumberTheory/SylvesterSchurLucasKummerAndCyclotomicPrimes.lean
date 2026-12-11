/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.NumberTheory.Primorial

import CslibFrontier.Foundations.NumberTheory.ZsigmondyWolstenholmeAndPepinKorselt
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.NormNum.Prime

/-!
# Kummer–Anton–Jacobsthal Binomials, Sylvester–Schur, and Elementary Dirichlet Progressions

Strictly computable (`0` `noncomputable` public declarations), strictly zero-`Real` and
zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`) formalization of three
pillars of elementary and `p`-adic number theory built directly atop Mathlib's zero-`Real`
`padicValNat`, `Nat.digits`, `Nat.factorization_choose'`, and `primorial` (and reusing
`Cslib.NumberTheory.ZsigmondyAndWolstenholme.exists_prime_ge_and_modEq_one` from
`ZsigmondyWolstenholmeAndPepinKorselt.lean` for `p ≡ 1 [MOD m]`):

1. **Kummer carries, multinomial valuation, Glaisher parity count, Stickelberger–Anton carry-unit
   congruences, and Jacobsthal–Kazandzidis valuation-boosted supercongruence:**
   * `kummerCarryAux` and `kummerCarryCount`: computable base-`p` ripple-carry adder count.
   * `kummer_choose_padicVal_eq_carries` and `kummer_multinomial_padicVal`: exact connections
     between `padicValNat`, base-`p` ripple carries, digit sums `(Nat.digits p _).sum`, and
     threshold carries for binomial and multinomial coefficients (E. E. Kummer, 1852).
   * `odd_choose_iff_and_glaisher_count`: bitwise criterion `Odd (n.choose k) ↔ k &&& (n - k) = 0`
     and J. W. L. Glaisher's (1899) `2 ^ (Nat.digits 2 n).sum` odd-binomial count.
   * `stickelberger_and_anton_unit_modEq`: L. Stickelberger's (1890) `p`-free factorial unit
     congruence and H. Anton (1869) / A. Granville's (1997) carry-unit refinement of Lucas's
     congruence (`Mathlib.Data.Nat.Choose.Lucas`) determining `(m + n).choose m / p ^ e` mod `p`
     for arbitrary carry count `e`.
   * `jacobsthal_kazandzidis_choose_dvd`: E. Jacobsthal (1952) and G. S. Kazandzidis's (1968)
     unbounded valuation-boosted supercongruence
     `p ^ (3 + v_p(a) + v_p(b) + v_p(a - b) + v_p(C(a, b))) ∣ C(p a, p b) - C(a, b)` for `p ≥ 5`
     and `3 ^ (2 + v_3(...))` for `p = 3` (strictly strengthening
     `ZsigmondyAndWolstenholme.ljunggren_choose_mod_prime_cube`), plus exact sharpness
     `¬ 3 ^ 3 ∣ C(6, 3) - C(2, 1)`.
2. **Three-term Hanson-style primorial, zero-`Real` Bertrand–Chebyshev, Ramanujan `2`-primes
   `iff`, and Sylvester–Schur:**
   * `primorial_pow_five_lt_and_lt_four_pow`: zero-`Real` three-term Hanson-style
     (`1 / 2 + 1 / 3 + 1 / 6`) primorial bound `primorial n ^ 5 < 432 ^ n`
     (`432 ^ (1 / 5) ≈ 3.366 < 4`) and strict `primorial n < 4 ^ n`, strengthening Mathlib's
     `primorial_le_four_pow` (strictly weaker than D. Hanson's (1972) `primorial n < 3 ^ n`,
     which is not proved here).
   * `bertrand_chebyshev_exists_prime` and `ramanujan_two_primes_Ioc_iff`: strictly zero-`Real`
     proof of Bertrand–Chebyshev (1845/1852; Mathlib's `Mathlib.NumberTheory.Bertrand` imports
     `Real`) and S. Ramanujan's (1919) exact two-primes-in-`(n, 2 n]` equivalence
     (`n = 4 ∨ 6 ≤ n`), complementing `CentralBinomPrimes.lean` and `PrimeCounting.lean`.
   * `sylvester_schur_theorem`: J. J. Sylvester (1892) and I. Schur's (1929) theorem (via
     P. Erdős, 1934) that for all `1 ≤ k ≤ n`, both `∏ j ∈ Icc 1 k, (n + j)` and
     `(n + k).choose k` have a prime divisor strictly exceeding `k`.
3. **Elementary quadratic and small-moduli Dirichlet progressions (zero `Real`, zero `Complex`):**
   * `exists_prime_gt_quadratic_progressions` and `dirichlet_small_moduli`: infinitude of primes in
     `3 [MOD 4]`, `2 [MOD 3]`, `5 [MOD 6]`, `3, 5, 7 [MOD 8]`, and every coprime residue class
     modulo `m ∈ {1, 2, 3, 4, 6, 8, 12}` via elementary quadratic supplements in
     `QuadraticAlgebra (ZMod q) (-1) 0` and `ZMod.mod_four_ne_three_of_sq_eq_neg_one`, paired with
     `ZsigmondyAndWolstenholme.exists_prime_ge_and_modEq_one` for `a ≡ 1 [MOD m]`.

## Main definitions

* `Cslib.NumberTheory.SylvesterSchurAndKummer.kummerCarryAux`: fuel-recursive base-`p`
  ripple-carry adder counter.
* `Cslib.NumberTheory.SylvesterSchurAndKummer.kummerCarryCount`: computable carry count when adding
  `m` and `n` in base `p`.

## Main results

* `Cslib.NumberTheory.SylvesterSchurAndKummer.kummer_choose_padicVal_eq_carries`,
  `Cslib.NumberTheory.SylvesterSchurAndKummer.kummer_multinomial_padicVal`: Kummer's binomial
  carry and multinomial `p`-adic valuation theorems.
* `Cslib.NumberTheory.SylvesterSchurAndKummer.odd_choose_iff_and_glaisher_count`: bitwise parity
  criterion and Glaisher's `2 ^ (Nat.digits 2 n).sum` odd-binomial count.
* `Cslib.NumberTheory.SylvesterSchurAndKummer.stickelberger_and_anton_unit_modEq`: Stickelberger
  factorial unit and Anton–Granville binomial carry-unit congruences mod `p`.
* `Cslib.NumberTheory.SylvesterSchurAndKummer.jacobsthal_kazandzidis_choose_dvd`: valuation-boosted
  Jacobsthal–Kazandzidis supercongruence for `p ≥ 5` and `p = 3` with sharpness.
* `Cslib.NumberTheory.SylvesterSchurAndKummer.primorial_pow_five_lt_and_lt_four_pow`:
  three-term Hanson-style `primorial n ^ 5 < 432 ^ n` (`432 ^ (1 / 5) ≈ 3.366 < 4`) and strict
  `primorial n < 4 ^ n` primorial bounds (weaker than Hanson's `3 ^ n`).
* `Cslib.NumberTheory.SylvesterSchurAndKummer.bertrand_chebyshev_exists_prime`,
  `Cslib.NumberTheory.SylvesterSchurAndKummer.ramanujan_two_primes_Ioc_iff`: zero-`Real`
  Bertrand–Chebyshev and Ramanujan's two-primes `iff`.
* `Cslib.NumberTheory.SylvesterSchurAndKummer.sylvester_schur_theorem`: Sylvester–Schur prime
  divisor `> k` of `k` consecutive integers exceeding `k`.
* `Cslib.NumberTheory.SylvesterSchurAndKummer.exists_prime_gt_quadratic_progressions`,
  `Cslib.NumberTheory.SylvesterSchurAndKummer.dirichlet_small_moduli`: elementary quadratic and
  complete small-moduli (`m ∈ {1, 2, 3, 4, 6, 8, 12}`) Dirichlet progressions.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.NumberTheory.SylvesterSchurAndKummer

open scoped BigOperators

universe u

/-! ### 1. Kummer carries, multinomial valuation, Glaisher, Stickelberger–Anton, and Jacobsthal -/

/-- Fuel-recursive ripple-carry counter for adding `m` and `n` in base `p` with incoming carry
`c`. -/
@[expose] def kummerCarryAux (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | k + 1, m, n, c =>
    if p < 2 then 0
    else
      let c' := if p ≤ m % p + n % p + c then 1 else 0
      c' + kummerCarryAux p k (m / p) (n / p) c'

/-- Computable number of carries generated when adding `m` and `n` in base `p`. -/
@[expose] def kummerCarryCount (p m n : ℕ) : ℕ :=
  kummerCarryAux p (m + n + 1) m n 0

private theorem padicValNat_eq_factorization {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p n = n.factorization p := by
  rw [Nat.padicValNat_def, Nat.multiplicity_eq_factorization hp]

private theorem digits_sum_rec {p : ℕ} (hp : 2 ≤ p) (x : ℕ) :
    (Nat.digits p x).sum = x % p + (Nat.digits p (x / p)).sum := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp only [Nat.digits_zero, List.sum_nil, Nat.zero_mod, Nat.zero_div, add_zero]
  · rw [Nat.digits_def' (by omega) hx, List.sum_cons]

private theorem kummerCarryAux_digit_sum {p : ℕ} (hp : 2 ≤ p) :
    ∀ (k m n c : ℕ), c ≤ 1 → m + n + c ≤ k →
      (p - 1) * kummerCarryAux p k m n c + (Nat.digits p (m + n + c)).sum =
        (Nat.digits p m).sum + (Nat.digits p n).sum + c := by
  intro k
  induction k with
  | zero =>
    intro m n c _ hle
    have hm : m = 0 := by omega
    have hn : n = 0 := by omega
    have hc : c = 0 := by omega
    subst hm hn hc
    simp only [kummerCarryAux, mul_zero, add_zero, Nat.digits_zero, List.sum_nil]
  | succ k ih =>
    intro m n c hc hle
    simp only [kummerCarryAux, show ¬ p < 2 by omega, ↓reduceIte]
    set c' : ℕ := if p ≤ m % p + n % p + c then 1 else 0
    have hc' : c' ≤ 1 := by simp only [c']; split_ifs <;> omega
    have hmod_add : (m + n + c) % p + p * c' = m % p + n % p + c := by
      have hm_lt : m % p < p := Nat.mod_lt m (by omega)
      have hn_lt : n % p < p := Nat.mod_lt n (by omega)
      have hdiv_eq : (m + n + c) = p * (m / p + n / p) + (m % p + n % p + c) := by
        have h1 := Nat.div_add_mod m p
        have h2 := Nat.div_add_mod n p
        rw [Nat.mul_add]
        omega
      rw [hdiv_eq, Nat.mul_add_mod]
      simp only [c']
      split_ifs with hge
      · have hlt : m % p + n % p + c - p < p := by omega
        have hmod : (m % p + n % p + c) % p = m % p + n % p + c - p := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
        omega
      · rw [Nat.mod_eq_of_lt (by omega : m % p + n % p + c < p)]
        omega
    have hdiv_add : (m + n + c) / p = m / p + n / p + c' := by
      have h1 := Nat.div_add_mod (m + n + c) p
      have h2 := Nat.div_add_mod m p
      have h3 := Nat.div_add_mod n p
      have hmul : p * ((m + n + c) / p) = p * (m / p + n / p + c') := by
        rw [Nat.mul_add, Nat.mul_add]
        omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) hmul
    have hstep_le : m / p + n / p + c' ≤ k := by
      rw [← hdiv_add]
      have h1 := Nat.div_add_mod (m + n + c) p
      by_cases h0 : m + n + c ≤ 1
      · have : (m + n + c) / p = 0 := Nat.div_eq_of_lt (by omega)
        omega
      · have h2 : 2 * ((m + n + c) / p) ≤ p * ((m + n + c) / p) := Nat.mul_le_mul_right _ hp
        omega
    have hih := ih (m / p) (n / p) c' hc' hstep_le
    rw [digits_sum_rec hp (m + n + c), digits_sum_rec hp m, digits_sum_rec hp n, hdiv_add,
      Nat.mul_add]
    have hpc' : (p - 1) * c' + c' = p * c' := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    omega

/-- E. E. Kummer's (1852) exact binomial carry theorem, base-`p` digit-sum identity, and
threshold-carry characterization. -/
theorem kummer_choose_padicVal_eq_carries {p : ℕ} (hp : p.Prime) (m n : ℕ) :
    padicValNat p ((m + n).choose m) = kummerCarryCount p m n ∧
      (p - 1) * padicValNat p ((m + n).choose m) + (Nat.digits p (m + n)).sum =
        (Nat.digits p m).sum + (Nat.digits p n).sum ∧
      kummerCarryCount p m n =
        ((Finset.Icc 1 (m + n)).filter (fun j => p ^ j ≤ m % p ^ j + n % p ^ j)).card := by
  have hpos : (m + n).choose m ≠ 0 := (Nat.choose_pos (Nat.le_add_right m n)).ne'
  have hval : padicValNat p ((m + n).choose m) = ((m + n).choose m).factorization p :=
    padicValNat_eq_factorization hp _
  have hdigit : (p - 1) * padicValNat p ((m + n).choose m) + (Nat.digits p (m + n)).sum =
      (Nat.digits p m).sum + (Nat.digits p n).sum := by
    have hprod : (m + n).choose m * m.factorial * n.factorial = (m + n).factorial := by
      simpa only [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m n)
    have hfac := congrArg (fun x : ℕ => x.factorization p) hprod
    rw [Nat.factorization_mul (mul_ne_zero hpos (Nat.factorial_ne_zero m))
        (Nat.factorial_ne_zero n),
      Nat.factorization_mul hpos (Nat.factorial_ne_zero m)] at hfac
    simp only [Finsupp.add_apply] at hfac
    have hL1 := Nat.sub_one_mul_factorization_factorial (n := m + n) hp
    have hL2 := Nat.sub_one_mul_factorization_factorial (n := m) hp
    have hL3 := Nat.sub_one_mul_factorization_factorial (n := n) hp
    have hd1 := Nat.digit_sum_le p (m + n)
    have hd2 := Nat.digit_sum_le p m
    have hd3 := Nat.digit_sum_le p n
    rw [hval]
    have hmul : (p - 1) * ((m + n).choose m).factorization p +
        (p - 1) * m.factorial.factorization p + (p - 1) * n.factorial.factorization p =
        (p - 1) * (m + n).factorial.factorization p := by
      rw [← hfac]; ring
    omega
  have hcarry_dig : (p - 1) * kummerCarryCount p m n + (Nat.digits p (m + n)).sum =
      (Nat.digits p m).sum + (Nat.digits p n).sum := by
    simpa only [kummerCarryCount, add_zero] using
      kummerCarryAux_digit_sum hp.two_le (m + n + 1) m n 0 (by omega) (by omega)
  have heq_carry : padicValNat p ((m + n).choose m) = kummerCarryCount p m n := by
    have hmul_eq : (p - 1) * padicValNat p ((m + n).choose m) =
        (p - 1) * kummerCarryCount p m n := by omega
    exact Nat.eq_of_mul_eq_mul_left (by have := hp.two_le; omega) hmul_eq
  refine ⟨heq_carry, hdigit, ?_⟩
  rw [← heq_carry, hval]
  have hlog : Nat.log p (n + m) < m + n + 1 := by
    have hle : Nat.log p (n + m) ≤ n + m := Nat.log_le_self p (n + m)
    omega
  have hch := Nat.factorization_choose' (p := p) (n := n) (k := m) (b := m + n + 1) hp hlog
  rw [add_comm n m] at hch
  rw [hch]
  have hI : Finset.Ico 1 (m + n + 1) = Finset.Icc 1 (m + n) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hI]

/-- E. E. Kummer's (1852) exact multinomial `p`-adic valuation formula in terms of base-`p` digit
sums. -/
theorem kummer_multinomial_padicVal {ι : Type u} {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (a : ι → ℕ) :
    (p - 1) * padicValNat p (Nat.multinomial s a) + (Nat.digits p (∑ i ∈ s, a i)).sum =
      ∑ i ∈ s, (Nat.digits p (a i)).sum := by
  have hpos : Nat.multinomial s a ≠ 0 := (Nat.multinomial_pos s a).ne'
  have hprod_ne : (∏ i ∈ s, (a i).factorial) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero (a i)
  have hspec := Nat.multinomial_spec s a
  have hfac := congrArg (fun x : ℕ => x.factorization p) hspec
  rw [Nat.factorization_mul hprod_ne hpos, Finsupp.add_apply,
    Nat.factorization_prod (fun i _ => Nat.factorial_ne_zero (a i)), Finset.sum_apply'] at hfac
  have hmul : (∑ i ∈ s, (p - 1) * (a i).factorial.factorization p) +
      (p - 1) * (Nat.multinomial s a).factorization p =
      (p - 1) * (∑ i ∈ s, a i).factorial.factorization p := by
    rw [← Finset.mul_sum, ← Nat.mul_add, hfac]
  have hsum_leg :
      (∑ i ∈ s, (p - 1) * (a i).factorial.factorization p) + ∑ i ∈ s, (Nat.digits p (a i)).sum =
      ∑ i ∈ s, a i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hL := Nat.sub_one_mul_factorization_factorial (n := a i) hp
    have hd := Nat.digit_sum_le p (a i)
    omega
  have hLtot := Nat.sub_one_mul_factorization_factorial (n := ∑ i ∈ s, a i) hp
  have hdtot := Nat.digit_sum_le p (∑ i ∈ s, a i)
  rw [padicValNat_eq_factorization hp _]
  omega

private theorem and_div_two (a b : ℕ) : (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
  rw [← Nat.shiftRight_eq_div_pow _ 1, ← Nat.shiftRight_eq_div_pow _ 1,
    ← Nat.shiftRight_eq_div_pow _ 1, Nat.shiftRight_and_distrib]

private theorem kummerCarryAux_zero_zero (p : ℕ) :
    ∀ k : ℕ, kummerCarryAux p k 0 0 0 = 0
  | 0 => rfl
  | k + 1 => by
    simp only [kummerCarryAux, Nat.zero_mod, add_zero, Nat.zero_div]
    split_ifs <;> first | omega | simp only [zero_add, kummerCarryAux_zero_zero p k]

private theorem kummerCarryAux_two_eq_zero_iff :
    ∀ (k a b : ℕ), a + b ≤ k → (kummerCarryAux 2 k a b 0 = 0 ↔ a &&& b = 0) := by
  intro k
  induction k with
  | zero =>
    intro a b h
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb
    rfl
  | succ k ih =>
    intro a b h
    by_cases hab : a = 0 ∧ b = 0
    · rcases hab with ⟨rfl, rfl⟩
      rw [kummerCarryAux_zero_zero, Nat.zero_and]
    · simp only [kummerCarryAux, show ¬ (2 : ℕ) < 2 by decide, ↓reduceIte, add_zero]
      have hbit : (a &&& b) % 2 = if 2 ≤ a % 2 + b % 2 then 1 else 0 := by
        have h1 : (a &&& b) % 2 = (a % 2) &&& (b % 2) := by
          rw [show (2 : ℕ) = 2 ^ 1 by rfl, Nat.and_mod_two_pow]
        rw [h1]
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases ha2 with ha | ha <;> rcases hb2 with hb | hb <;> rw [ha, hb] <;> decide
      have hdiv : (a &&& b) / 2 = (a / 2) &&& (b / 2) := and_div_two a b
      have hstep : a / 2 + b / 2 ≤ k := by
        have h1 := Nat.div_add_mod a 2
        have h2 := Nat.div_add_mod b 2
        omega
      by_cases hge : 2 ≤ a % 2 + b % 2
      · rw [ite_eq_left hge]
        constructor
        · intro h0; omega
        · intro h0
          have hm0 : (a &&& b) % 2 = 0 := by rw [h0]
          rw [hbit, ite_eq_left hge] at hm0
          omega
      · rw [ite_eq_right hge, zero_add, ih (a / 2) (b / 2) hstep]
        have hm0 : (a &&& b) % 2 = 0 := by rw [hbit, ite_eq_right hge]
        constructor
        · intro h0
          have hdm := Nat.div_add_mod (a &&& b) 2
          have hdv : (a &&& b) / 2 = 0 := by rw [hdiv, h0]
          rw [hdv, hm0] at hdm
          omega
        · intro h0
          rw [← hdiv, h0]

private theorem card_and_sub_eq_zero (n : ℕ) :
    ((Finset.range (n + 1)).filter (fun k => k &&& (n - k) = 0)).card =
      2 ^ (Nat.digits 2 n).sum := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · decide
    · let q := n / 2
      have hand_step : ∀ (r j : ℕ), r ≤ n % 2 → 2 * j + r ≤ n →
          ((2 * j + r) &&& (n - (2 * j + r)) = 0 ↔ j &&& (q - j) = 0) := by
        clear ih
        intro r j hr hj
        have hmod : ((2 * j + r) &&& (n - (2 * j + r))) % 2 = 0 := by
          rw [show (2 : ℕ) = 2 ^ 1 from rfl, Nat.and_mod_two_pow, pow_one]
          rcases (by omega : (2 * j + r) % 2 = 0 ∨ (n - (2 * j + r)) % 2 = 0) with h | h
          · rw [h, Nat.zero_and]
          · rw [h, Nat.and_zero]
        have hdiv : ((2 * j + r) &&& (n - (2 * j + r))) / 2 = j &&& (q - j) := by
          rw [and_div_two, show (2 * j + r) / 2 = j by omega,
            show (n - (2 * j + r)) / 2 = q - j by omega]
        have hdm := Nat.div_add_mod ((2 * j + r) &&& (n - (2 * j + r))) 2
        omega
      have hih := ih q (Nat.div_lt_self hn (by decide))
      have hdig : (Nat.digits 2 n).sum = n % 2 + (Nat.digits 2 q).sum :=
        digits_sum_rec (by decide) n
      clear ih
      rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
      · rw [hdig, hpar, zero_add, ← hih]
        have hev : ∀ k < n + 1, k &&& (n - k) = 0 → k % 2 = 0 := by
          clear hih hdig hand_step
          intro k hk h0
          by_contra hne
          have hbit : (k &&& (n - k)) % 2 = 1 := by
            rw [show (2 : ℕ) = 2 ^ 1 from rfl, Nat.and_mod_two_pow, pow_one,
              show k % 2 = 1 by omega, show (n - k) % 2 = 1 by omega]
            rfl
          rw [h0] at hbit
          omega
        refine Finset.card_bij (fun k _ => k / 2) ?_ ?_ ?_
        · intro k hk
          clear hih hdig
          rw [Finset.mem_filter, Finset.mem_range] at hk ⊢
          have hk_even := hev k hk.left hk.right
          refine ⟨by omega, (hand_step 0 (k / 2) (by omega) (by omega)).mp ?_⟩
          rw [show 2 * (k / 2) + 0 = k by omega]
          exact hk.right
        · intro k₁ hk₁ k₂ hk₂ heq
          clear hih hdig hand_step
          rw [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
          have h1 := hev k₁ hk₁.left hk₁.right
          have h2 := hev k₂ hk₂.left hk₂.right
          omega
        · intro j hj
          clear hih hdig hev
          rw [Finset.mem_filter, Finset.mem_range] at hj
          refine ⟨2 * j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            (hand_step 0 j (by omega) (by omega)).mpr hj.right⟩,
            Nat.mul_div_cancel_left j (by decide)⟩
      · let Sq := (Finset.range (q + 1)).filter (fun j => j &&& (q - j) = 0)
        have hEq : (Finset.range (n + 1)).filter (fun k => k &&& (n - k) = 0) =
            Sq.image (fun j => 2 * j) ∪ Sq.image (fun j => 2 * j + 1) := by
          clear hih hdig
          ext k
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image, Sq]
          constructor
          · intro ⟨hk, h0⟩
            rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
            · left
              refine ⟨k / 2, ⟨by omega, (hand_step 0 (k / 2) (by omega) (by omega)).mp ?_⟩,
                by omega⟩
              rwa [show 2 * (k / 2) + 0 = k by omega]
            · right
              refine ⟨k / 2, ⟨by omega, (hand_step 1 (k / 2) (by omega) (by omega)).mp ?_⟩,
                by omega⟩
              rwa [show 2 * (k / 2) + 1 = k by omega]
          · rintro (⟨j, ⟨hj, h0⟩, rfl⟩ | ⟨j, ⟨hj, h0⟩, rfl⟩)
            · exact ⟨by omega, (hand_step 0 j (by omega) (by omega)).mpr h0⟩
            · exact ⟨by omega, (hand_step 1 j (by omega) (by omega)).mpr h0⟩
        have hdisj : Disjoint (Sq.image (fun j => 2 * j)) (Sq.image (fun j => 2 * j + 1)) := by
          clear hih hdig hand_step hEq
          rw [Finset.disjoint_left]
          intro x h1 h2
          obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨j₂, _, heq⟩ := Finset.mem_image.mp h2
          omega
        rw [hEq, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun _ _ h => by omega),
          Finset.card_image_of_injective _ (fun _ _ h => by omega),
          hdig, hpar, pow_add, pow_one, two_mul]
        exact congrArg (fun x => x + x) hih

/-- `2`-adic bitwise parity criterion (`Odd (n.choose k) ↔ k &&& (n - k) = 0`) and J. W. L.
Glaisher's (1899) exact odd-binomial counting formula
`#{k ≤ n : Odd (n.choose k)} = 2 ^ (Nat.digits 2 n).sum`. -/
theorem odd_choose_iff_and_glaisher_count (n : ℕ) :
    (∀ k : ℕ, k ≤ n → (Odd (n.choose k) ↔ k &&& (n - k) = 0)) ∧
      ((Finset.range (n + 1)).filter (fun k => Odd (n.choose k))).card =
        2 ^ (Nat.digits 2 n).sum := by
  have hiff : ∀ k : ℕ, k ≤ n → (Odd (n.choose k) ↔ k &&& (n - k) = 0) := by
    intro k hkn
    have hpos : n.choose k ≠ 0 := (Nat.choose_pos hkn).ne'
    have hadd : k + (n - k) = n := Nat.add_sub_of_le hkn
    have hkum := (kummer_choose_padicVal_eq_carries Nat.prime_two k (n - k)).left
    rw [hadd] at hkum
    have hodd : Odd (n.choose k) ↔ padicValNat 2 (n.choose k) = 0 := by
      rw [padicValNat_eq_factorization Nat.prime_two _]
      constructor
      · intro ho
        have hndvd : ¬ 2 ∣ n.choose k := by
          obtain ⟨t, ht⟩ := ho
          omega
        exact Nat.factorization_eq_zero_of_not_dvd hndvd
      · intro h0
        have hndvd : ¬ 2 ∣ n.choose k := fun hd => by
          have h1 := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hpos).mp hd
          omega
        exact Nat.odd_iff.mpr (by omega)
    rw [hodd, hkum, kummerCarryCount]
    exact kummerCarryAux_two_eq_zero_iff (k + (n - k) + 1) k (n - k) (by omega)
  refine ⟨hiff, ?_⟩
  rw [← card_and_sub_eq_zero n]
  congr 1
  refine Finset.filter_congr fun k hk => ?_
  exact hiff k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

private theorem padicValNat_factorial_step {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p n.factorial = n / p + padicValNat p (n / p).factorial := by
  rw [padicValNat_eq_factorization hp, padicValNat_eq_factorization hp]
  have h1 := Nat.sub_one_mul_factorization_factorial (n := n) hp
  have h2 := Nat.sub_one_mul_factorization_factorial (n := n / p) hp
  have hd1 := Nat.digit_sum_le p n
  have hd2 := Nat.digit_sum_le p (n / p)
  have hrec := digits_sum_rec hp.two_le n
  have hdm := Nat.div_add_mod n p
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have hmul : (p - 1) * n.factorial.factorization p =
      (p - 1) * (n / p + (n / p).factorial.factorization p) := by
    rw [Nat.mul_add]
    have : (p - 1) * (n / p) + n / p = p * (n / p) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_le]
    omega
  exact Nat.eq_of_mul_eq_mul_left hp1 hmul

private theorem pow_padicValNat_dvd_self (p n : ℕ) : p ^ padicValNat p n ∣ n :=
  ⟨n.divMaxPow p, (Nat.divMaxPow_mul_pow_padicValNat p n).symm.trans (mul_comm _ _)⟩

private theorem div_pow_padicValNat_mul {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b) / p ^ padicValNat p (a * b) =
      (a / p ^ padicValNat p a) * (b / p ^ padicValNat p b) := by
  have hv : padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
    rw [padicValNat_eq_factorization hp, padicValNat_eq_factorization hp,
      padicValNat_eq_factorization hp, Nat.factorization_mul ha hb, Finsupp.add_apply]
  refine Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos (padicValNat p (a * b))) ?_
  rw [Nat.div_mul_cancel (pow_padicValNat_dvd_self p _), hv, pow_add]
  calc a * b = (a / p ^ padicValNat p a * p ^ padicValNat p a) *
        (b / p ^ padicValNat p b * p ^ padicValNat p b) := by
          rw [Nat.div_mul_cancel (pow_padicValNat_dvd_self p a),
            Nat.div_mul_cancel (pow_padicValNat_dvd_self p b)]
    _ = _ := by ring

private theorem pFree_factorial_step {p : ℕ} (hp : p.Prime) (n : ℕ) :
    let u := fun k => k.factorial / p ^ padicValNat p k.factorial
    ((u n : ℕ) : ZMod p) =
      (-1 : ZMod p) ^ (n / p) * ((n % p).factorial : ZMod p) * ((u (n / p) : ℕ) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  induction n with
  | zero =>
    simp only [Nat.factorial_zero, Nat.zero_div, Nat.zero_mod, pow_zero, Nat.div_one,
      Nat.cast_one, mul_one, padicValNat_eq_factorization hp, Nat.factorization_one,
      Finsupp.coe_zero, Pi.zero_apply]
  | succ n ih =>
    dsimp only at ih ⊢
    by_cases hdvd : p ∣ n + 1
    · obtain ⟨q, hq⟩ := hdvd
      have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hq; omega
      have hdiv_succ : (n + 1) / p = q := by rw [hq, Nat.mul_div_cancel_left q hp.pos]
      have hmod_succ : (n + 1) % p = 0 := by rw [hq, Nat.mul_mod_right]
      have hn_eq : n = p * (q - 1) + (p - 1) := by
        have hpq : p * q = p * (q - 1) + p := by
          rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hq_pos]
        have := hp.two_le
        omega
      have hdiv_n : n / p = q - 1 := by
        rw [hn_eq, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by have := hp.two_le; omega), add_zero]
      have hmod_n : n % p = p - 1 := by
        rw [hn_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := hp.two_le; omega)]
      have hp_unit : p / p ^ padicValNat p p = 1 := by
        rw [padicValNat_eq_factorization hp, hp.factorization_self, pow_one, Nat.div_self hp.pos]
      have hu_succ : (n + 1).factorial / p ^ padicValNat p (n + 1).factorial =
          (q / p ^ padicValNat p q) * (n.factorial / p ^ padicValNat p n.factorial) := by
        rw [Nat.factorial_succ, div_pow_padicValNat_mul hp (by omega) (Nat.factorial_ne_zero n),
          hq, div_pow_padicValNat_mul hp hp.ne_zero (by omega), hp_unit, one_mul]
      have hu_q : q.factorial / p ^ padicValNat p q.factorial =
          (q / p ^ padicValNat p q) *
            ((q - 1).factorial / p ^ padicValNat p (q - 1).factorial) := by
        conv_lhs => rw [show q = (q - 1) + 1 by omega, Nat.factorial_succ,
          show (q - 1) + 1 = q by omega]
        exact div_pow_padicValNat_mul hp (by omega) (Nat.factorial_ne_zero (q - 1))
      rw [hdiv_succ, hmod_succ, Nat.factorial_zero, Nat.cast_one, mul_one, hu_succ, Nat.cast_mul,
        ih, hdiv_n, hmod_n, ZMod.wilsons_lemma p, hu_q, Nat.cast_mul,
        show (-1 : ZMod p) ^ q = (-1 : ZMod p) ^ (q - 1) * (-1 : ZMod p) by
          rw [← pow_succ, Nat.sub_add_cancel hq_pos]]
      ring
    · have hm : n % p + 1 < p := by
        have hlt := Nat.mod_lt n hp.pos
        by_contra hge
        exact hdvd ⟨n / p + 1, by
          have := Nat.div_add_mod n p; rw [Nat.mul_add, mul_one]; omega⟩
      have hdiv_succ : (n + 1) / p = n / p := by
        have h2 : n + 1 = p * (n / p) + (n % p + 1) := by have := Nat.div_add_mod n p; omega
        rw [h2, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hm, add_zero]
      have hmod_succ : (n + 1) % p = n % p + 1 := by
        have h1 := Nat.div_add_mod n p
        have h2 := Nat.div_add_mod (n + 1) p
        rw [hdiv_succ] at h2
        omega
      have hu_succ : (n + 1).factorial / p ^ padicValNat p (n + 1).factorial =
          (n + 1) * (n.factorial / p ^ padicValNat p n.factorial) := by
        rw [Nat.factorial_succ, div_pow_padicValNat_mul hp (by omega) (Nat.factorial_ne_zero n),
          padicValNat_eq_factorization hp, Nat.factorization_eq_zero_of_not_dvd hdvd, pow_zero,
          Nat.div_one]
      rw [hu_succ, Nat.cast_mul, ih, hdiv_succ, hmod_succ, Nat.factorial_succ, Nat.cast_mul,
        show ((n + 1 : ℕ) : ZMod p) = ((n % p + 1 : ℕ) : ZMod p) by
          rw [← hmod_succ, ZMod.natCast_mod]]
      ring

/-- L. Stickelberger's (1890) factorial `p`-free unit congruence and H. Anton's (1869) / A.
Granville's (1997) exact binomial carry-unit congruence determining `(m + n).choose m / p ^ e`
modulo `p` for every prime `p` and all `m, n : ℕ`. -/
theorem stickelberger_and_anton_unit_modEq {p : ℕ} (hp : p.Prime) :
    (∀ n L : ℕ, n < p ^ L →
        ((n.factorial / p ^ padicValNat p n.factorial : ℕ) : ℤ) ≡
          (-1 : ℤ) ^ padicValNat p n.factorial *
            (∏ j ∈ Finset.range L, (((n / p ^ j) % p).factorial : ℤ)) [ZMOD (p : ℤ)]) ∧
      (∀ m n L : ℕ, m + n < p ^ L →
        let e := kummerCarryCount p m n
        ¬ p ∣ (m + n).choose m / p ^ e ∧
          (((m + n).choose m / p ^ e : ℕ) : ℤ) *
              (∏ j ∈ Finset.range L,
                (((m / p ^ j) % p).factorial * ((n / p ^ j) % p).factorial : ℤ)) ≡
            (-1 : ℤ) ^ e *
              (∏ j ∈ Finset.range L, ((((m + n) / p ^ j) % p).factorial : ℤ)) [ZMOD (p : ℤ)]) := by
  have : Fact p.Prime := ⟨hp⟩
  have hstick : ∀ (L n : ℕ), n < p ^ L →
      ((n.factorial / p ^ padicValNat p n.factorial : ℕ) : ZMod p) =
        (-1 : ZMod p) ^ padicValNat p n.factorial *
          ∏ j ∈ Finset.range L, (((n / p ^ j) % p).factorial : ZMod p) := by
    intro L
    induction L with
    | zero =>
      intro n hn
      have hn0 : n = 0 := by rw [pow_zero] at hn; omega
      subst hn0
      simp only [Nat.factorial_zero, padicValNat_eq_factorization hp, Nat.factorization_one,
        Finsupp.coe_zero, Pi.zero_apply, pow_zero, Nat.div_one, Nat.cast_one, Finset.range_zero,
        Finset.prod_empty, mul_one]
    | succ L ih =>
      intro n hn
      have hdiv_lt : n / p < p ^ L := Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])
      rw [pFree_factorial_step hp n, ih (n / p) hdiv_lt, padicValNat_factorial_step hp n, pow_add,
        Finset.prod_range_succ']
      simp only [pow_zero, Nat.div_one, pow_succ', ← Nat.div_div_eq_div_mul]
      ring
  have hstick_int : ∀ n L : ℕ, n < p ^ L →
      ((n.factorial / p ^ padicValNat p n.factorial : ℕ) : ℤ) ≡
        (-1 : ℤ) ^ padicValNat p n.factorial *
          (∏ j ∈ Finset.range L, (((n / p ^ j) % p).factorial : ℤ)) [ZMOD (p : ℤ)] := by
    intro n L hn
    rw [← ZMod.intCast_eq_intCast_iff]
    simpa only [Int.cast_natCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_prod] using hstick L n hn
  refine ⟨hstick_int, ?_⟩
  intro m n L hmn
  dsimp only
  set e := kummerCarryCount p m n
  have he : e = padicValNat p ((m + n).choose m) :=
    (kummer_choose_padicVal_eq_carries hp m n).left.symm
  have hpos : (m + n).choose m ≠ 0 := (Nat.choose_pos (Nat.le_add_right m n)).ne'
  have hndvd : ¬ p ∣ (m + n).choose m / p ^ e := by
    rw [he]
    rintro ⟨t, ht⟩
    have hmul := Nat.div_mul_cancel (pow_padicValNat_dvd_self p ((m + n).choose m))
    have h1 : p ^ (padicValNat p ((m + n).choose m) + 1) ∣ (m + n).choose m :=
      ⟨t, by symm; rw [pow_succ, mul_assoc, ← ht, mul_comm, hmul]⟩
    have hle := (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hpos).mp h1
    rw [← Nat.padicValNat_def] at hle
    omega
  refine ⟨hndvd, ?_⟩
  have hprod : (m + n).choose m * m.factorial * n.factorial = (m + n).factorial := by
    simpa only [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m n)
  have hv_sum : e + padicValNat p m.factorial + padicValNat p n.factorial =
      padicValNat p (m + n).factorial := by
    rw [he, padicValNat_eq_factorization hp, padicValNat_eq_factorization hp,
      padicValNat_eq_factorization hp, padicValNat_eq_factorization hp, ← hprod,
      Nat.factorization_mul (mul_ne_zero hpos (Nat.factorial_ne_zero m)) (Nat.factorial_ne_zero n),
      Nat.factorization_mul hpos (Nat.factorial_ne_zero m), Finsupp.add_apply, Finsupp.add_apply]
  have hu_mul : ((m + n).choose m / p ^ e) * (m.factorial / p ^ padicValNat p m.factorial) *
      (n.factorial / p ^ padicValNat p n.factorial) =
      (m + n).factorial / p ^ padicValNat p (m + n).factorial := by
    rw [he, ← hprod, div_pow_padicValNat_mul hp (mul_ne_zero hpos (Nat.factorial_ne_zero m))
      (Nat.factorial_ne_zero n), div_pow_padicValNat_mul hp hpos (Nat.factorial_ne_zero m)]
  rw [← ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_prod]
  rw [Finset.prod_mul_distrib]
  have hcast_u : (((m + n).choose m / p ^ e : ℕ) : ZMod p) *
      ((m.factorial / p ^ padicValNat p m.factorial : ℕ) : ZMod p) *
      ((n.factorial / p ^ padicValNat p n.factorial : ℕ) : ZMod p) =
      (((m + n).factorial / p ^ padicValNat p (m + n).factorial : ℕ) : ZMod p) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, hu_mul]
  have hsm := hstick L m (lt_of_le_of_lt (Nat.le_add_right m n) hmn)
  have hsn := hstick L n (lt_of_le_of_lt (Nat.le_add_left n m) hmn)
  have hsmn := hstick L (m + n) hmn
  have hunit_ne : (-1 : ZMod p) ^ padicValNat p m.factorial *
      (-1 : ZMod p) ^ padicValNat p n.factorial ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  apply mul_left_cancel₀ hunit_ne
  have hEq : (-1 : ZMod p) ^ padicValNat p (m + n).factorial =
      (-1 : ZMod p) ^ e *
        ((-1 : ZMod p) ^ padicValNat p m.factorial *
          (-1 : ZMod p) ^ padicValNat p n.factorial) := by
    rw [← hv_sum, pow_add, pow_add]; ring
  calc (-1 : ZMod p) ^ padicValNat p m.factorial * (-1 : ZMod p) ^ padicValNat p n.factorial *
        ((((m + n).choose m / p ^ e : ℕ) : ZMod p) *
          ((∏ j ∈ Finset.range L, (((m / p ^ j) % p).factorial : ZMod p)) *
           (∏ j ∈ Finset.range L, (((n / p ^ j) % p).factorial : ZMod p))))
      = (((m + n).choose m / p ^ e : ℕ) : ZMod p) *
          ((-1 : ZMod p) ^ padicValNat p m.factorial *
            ∏ j ∈ Finset.range L, (((m / p ^ j) % p).factorial : ZMod p)) *
          ((-1 : ZMod p) ^ padicValNat p n.factorial *
            ∏ j ∈ Finset.range L, (((n / p ^ j) % p).factorial : ZMod p)) := by ring
    _ = (((m + n).factorial / p ^ padicValNat p (m + n).factorial : ℕ) : ZMod p) := by
          rw [← hsm, ← hsn, hcast_u]
    _ = (-1 : ZMod p) ^ padicValNat p (m + n).factorial *
          ∏ j ∈ Finset.range L, ((((m + n) / p ^ j) % p).factorial : ZMod p) := hsmn
    _ = _ := by rw [hEq]; ring

/-! #### Jacobsthal–Kazandzidis valuation-boosted supercongruence -/

private def invMod (p k r : ℕ) : ZMod (p ^ k) :=
  if h : Nat.Coprime r (p ^ k) then ((ZMod.unitOfCoprime r h)⁻¹ : (ZMod (p ^ k))ˣ) else 0

private theorem invMod_eq {p k r : ℕ} (h : Nat.Coprime r (p ^ k)) :
    invMod p k r = ((ZMod.unitOfCoprime r h)⁻¹ : (ZMod (p ^ k))ˣ) := by
  unfold invMod
  split_ifs
  rfl

private theorem prod_linear_coeff_zero_one_two {ι R : Type*} [CommRing R] (s : Finset ι)
    (a : ι → R) :
    let P : Polynomial R := ∏ i ∈ s, (Polynomial.C (a i) * Polynomial.X + 1)
    P.coeff 0 = 1 ∧
      P.coeff 1 = ∑ i ∈ s, a i ∧
      2 * P.coeff 2 = (∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp only [Finset.prod_empty, Polynomial.coeff_one, ↓reduceIte],
      by simp only [Finset.prod_empty, Finset.sum_empty, Polynomial.coeff_one,
        Nat.one_ne_zero, ↓reduceIte],
      by simp only [Finset.prod_empty, Finset.sum_empty, Polynomial.coeff_one,
        OfNat.ofNat_ne_zero, ↓reduceIte, mul_zero, zero_pow (by decide : 2 ≠ 0), sub_self]⟩
  | insert i s hi ih =>
    dsimp only at ih ⊢
    obtain ⟨h0, h1, h2⟩ := ih
    set Q : Polynomial R := ∏ j ∈ s, (Polynomial.C (a j) * Polynomial.X + 1)
    rw [Finset.prod_insert hi]
    have hc0 : ((Polynomial.C (a i) * Polynomial.X + 1) * Q).coeff 0 = Q.coeff 0 := by
      rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul_zero, mul_zero, zero_add]
    have hc1 : ((Polynomial.C (a i) * Polynomial.X + 1) * Q).coeff 1 =
        a i * Q.coeff 0 + Q.coeff 1 := by
      rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul]
    have hc2 : ((Polynomial.C (a i) * Polynomial.X + 1) * Q).coeff 2 =
        a i * Q.coeff 1 + Q.coeff 2 := by
      rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul]
    rw [hc0, hc1, hc2, h0, h1, Finset.sum_insert hi, Finset.sum_insert hi]
    refine ⟨rfl, by ring, ?_⟩
    linear_combination h2

private theorem sum_inv_sq_units_zmod_pow {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (k : ℕ) :
    haveI : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
    (3 : ZMod (p ^ k)) *
      (∑ u : (ZMod (p ^ k))ˣ, ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) ^ 2) = 0 := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  have hcop2 : Nat.Coprime 2 (p ^ k) :=
    Nat.Coprime.pow_right k ((hp.coprime_iff_not_dvd.mpr fun hd => by
      have := Nat.le_of_dvd (by decide) hd; omega).symm)
  let u2 : (ZMod (p ^ k))ˣ := ZMod.unitOfCoprime 2 hcop2
  have hu2_val : (u2 : ZMod (p ^ k)) = 2 := ZMod.coe_unitOfCoprime 2 hcop2
  let S : ZMod (p ^ k) :=
    ∑ u : (ZMod (p ^ k))ˣ, ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) ^ 2
  have hperm :
      ∑ u : (ZMod (p ^ k))ˣ, (((u2 * u)⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) ^ 2 = S :=
    Fintype.sum_equiv (Equiv.mulLeft u2) _ _ fun _ => rfl
  have hscale : (4 : ZMod (p ^ k)) *
      (∑ u : (ZMod (p ^ k))ˣ, (((u2 * u)⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) ^ 2) = S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h4 : (4 : ZMod (p ^ k)) = (u2 : ZMod (p ^ k)) ^ 2 := by rw [hu2_val]; norm_num
    rw [h4, ← mul_pow, mul_inv_rev, Units.val_mul]
    have hcan : (u2 : ZMod (p ^ k)) * (((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) *
        ((u2⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) = ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) := by
      calc (u2 : ZMod (p ^ k)) * (((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) *
              ((u2⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)))
          = ((u2 : ZMod (p ^ k)) * ((u2⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) *
              ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) := by ring
        _ = ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) := by rw [Units.mul_inv, one_mul]
    rw [hcan]
  rw [hperm] at hscale
  change (3 : ZMod (p ^ k)) * S = 0
  have : (3 : ZMod (p ^ k)) * S = (4 : ZMod (p ^ k)) * S - S := by ring
  rw [this, hscale, sub_self]

private theorem jk_coeff_dvd {p m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    let U : Finset ℕ := (Finset.Icc 1 (p * m)).filter (fun r => ¬ p ∣ r)
    let P : Polynomial ℤ := ∏ r ∈ U, (Polynomial.X + Polynomial.C (r : ℤ))
    let s := padicValNat p m
    ((5 ≤ p → (p : ℤ) ^ (2 + 2 * s) ∣ P.coeff 1 ∧ (p : ℤ) ^ (1 + s) ∣ P.coeff 2) ∧
     (p = 3 → (3 : ℤ) ^ (1 + 2 * s) ∣ P.coeff 1 ∧ (3 : ℤ) ^ s ∣ P.coeff 2)) := by
  dsimp only
  set U : Finset ℕ := (Finset.Icc 1 (p * m)).filter (fun r => ¬ p ∣ r)
  set P : Polynomial ℤ := ∏ r ∈ U, (Polynomial.X + Polynomial.C (r : ℤ))
  set s := padicValNat p m
  set E : ℕ := ∏ r ∈ U, r
  have hU_cop : ∀ r ∈ U, Nat.Coprime r p := fun r hr =>
    (hp.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hr).right).symm
  have hcop_pow : ∀ (x k : ℕ), Nat.Coprime x p → Nat.Coprime x (p ^ k) :=
    fun x k h => Nat.Coprime.pow_right k h
  have hmap_coeffs : ∀ k : ℕ,
      (P.coeff 1 : ZMod (p ^ k)) = (E : ZMod (p ^ k)) * ∑ r ∈ U, invMod p k r ∧
      (2 : ZMod (p ^ k)) * (P.coeff 2 : ZMod (p ^ k)) =
        (E : ZMod (p ^ k)) * ((∑ r ∈ U, invMod p k r) ^ 2 - ∑ r ∈ U, invMod p k r ^ 2) := by
    intro k
    have hmul_inv : ∀ r ∈ U, (r : ZMod (p ^ k)) * invMod p k r = 1 := by
      intro r hr
      have hc : Nat.Coprime r (p ^ k) := hcop_pow r k (hU_cop r hr)
      simp only [invMod, dite_eq_left hc]
      rw [← ZMod.coe_unitOfCoprime r hc, Units.mul_inv]
    have hP_map : P.map (Int.castRingHom (ZMod (p ^ k))) =
        Polynomial.C (E : ZMod (p ^ k)) *
          ∏ r ∈ U, (Polynomial.C (invMod p k r) * Polynomial.X + 1) := by
      have hCE : Polynomial.C (E : ZMod (p ^ k)) = ∏ r ∈ U, Polynomial.C (r : ZMod (p ^ k)) := by
        simp only [E, Nat.cast_prod, map_prod]
      rw [hCE, ← Finset.prod_mul_distrib]
      simp only [P, Polynomial.map_prod, Polynomial.map_add, Polynomial.map_X, eq_intCast,
        Int.cast_natCast, Polynomial.map_natCast, Polynomial.C_eq_natCast]
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [mul_add, mul_one, ← mul_assoc, ← Polynomial.C_eq_natCast, ← map_mul, hmul_inv r hr,
        map_one, one_mul, Polynomial.C_eq_natCast]
    obtain ⟨_, h1, h2⟩ := prod_linear_coeff_zero_one_two U (invMod p k)
    have hc1 : (P.coeff 1 : ZMod (p ^ k)) = (E : ZMod (p ^ k)) * ∑ r ∈ U, invMod p k r := by
      have := congrArg (fun f : Polynomial (ZMod (p ^ k)) => f.coeff 1) hP_map
      rw [Polynomial.coeff_map, eq_intCast, Polynomial.coeff_C_mul, h1] at this
      exact this
    have hc2 : (2 : ZMod (p ^ k)) * (P.coeff 2 : ZMod (p ^ k)) =
        (E : ZMod (p ^ k)) * ((∑ r ∈ U, invMod p k r) ^ 2 - ∑ r ∈ U, invMod p k r ^ 2) := by
      have := congrArg (fun f : Polynomial (ZMod (p ^ k)) => f.coeff 2) hP_map
      rw [Polynomial.coeff_map, eq_intCast, Polynomial.coeff_C_mul] at this
      rw [this, mul_left_comm, h2]
    exact ⟨hc1, hc2⟩
  have hps1_dvd : p ^ (s + 1) ∣ p * m := by
    rw [pow_succ']
    exact mul_dvd_mul_left p (pow_padicValNat_dvd_self p m)
  obtain ⟨d, hd_eq⟩ := hps1_dvd
  have hS2_three :
      (3 : ZMod (p ^ (s + 1))) * (∑ r ∈ U, invMod p (s + 1) r ^ 2) = 0 := by
    set L := p ^ (s + 1)
    have hL_pos : 0 < L := pow_pos hp.pos _
    have : NeZero L := ⟨hL_pos.ne'⟩
    have hU_blocks :
        ∑ r ∈ U, invMod p (s + 1) r ^ 2 =
          (d : ZMod L) * ∑ u : (ZMod L)ˣ, ((u⁻¹ : (ZMod L)ˣ) : ZMod L) ^ 2 := by
      have hU_eq : U = (Finset.range d).biUnion fun b =>
          ((Finset.range L).filter (fun a => Nat.Coprime a L)).image (fun a => b * L + a) := by
        ext r
        simp only [U, Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range,
          Finset.mem_image]
        constructor
        · intro ⟨⟨hr1, hrpm⟩, hndvd⟩
          have hr_lt : r < d * L := by
            have hlt_pm : r < p * m := by
              by_contra hge
              have heq : r = p * m := by omega
              exact hndvd (heq ▸ dvd_mul_right p m)
            rw [hd_eq, mul_comm] at hlt_pm
            exact hlt_pm
          refine ⟨r / L, Nat.div_lt_of_lt_mul (by rwa [mul_comm]), r % L,
            ⟨Nat.mod_lt r hL_pos, ?_⟩, by rw [mul_comm, Nat.div_add_mod]⟩
          have hcp : Nat.Coprime (r % L) p := by
            rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
            intro hpr
            apply hndvd
            have hpL : p ∣ L := dvd_pow_self p (Nat.succ_ne_zero s)
            have h1 : p ∣ L * (r / L) := dvd_mul_of_dvd_left hpL _
            have hsum : p ∣ L * (r / L) + r % L := Nat.dvd_add h1 hpr
            rwa [Nat.div_add_mod] at hsum
          exact hcop_pow _ (s + 1) hcp
        · rintro ⟨b, hb, a, ⟨haL, hacop⟩, rfl⟩
          have ha_pos : 1 ≤ a := by
            rcases Nat.eq_zero_or_pos a with rfl | h
            · simp only [Nat.coprime_zero_left] at hacop
              have : 1 < L := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero s)
              omega
            · exact h
          have hndvd_a : ¬ p ∣ a := fun hpa => by
            have hpL : p ∣ L := dvd_pow_self p (Nat.succ_ne_zero s)
            have h1 : p ∣ Nat.gcd a L := Nat.dvd_gcd hpa hpL
            rw [hacop] at h1
            exact hp.not_dvd_one h1
          refine ⟨⟨by omega, ?_⟩, ?_⟩
          · have hlt1 : b * L + a < (b + 1) * L := by rw [Nat.add_mul, one_mul]; omega
            have hle1 : (b + 1) * L ≤ d * L := Nat.mul_le_mul_right L hb
            have hpm : p * m = d * L := by rw [hd_eq, mul_comm]
            omega
          · intro hdvd
            apply hndvd_a
            have hpL : p ∣ L := dvd_pow_self p (Nat.succ_ne_zero s)
            have h1 : p ∣ b * L := dvd_mul_of_dvd_right hpL b
            exact (Nat.dvd_add_right h1).mp hdvd
      rw [hU_eq, Finset.sum_biUnion]
      · have hblock : ∀ b ∈ Finset.range d,
            ∑ r ∈ ((Finset.range L).filter (fun a => Nat.Coprime a L)).image (fun a => b * L + a),
              invMod p (s + 1) r ^ 2 = ∑ u : (ZMod L)ˣ, ((u⁻¹ : (ZMod L)ˣ) : ZMod L) ^ 2 := by
          intro b _
          rw [Finset.sum_image (fun x _ y _ h => by omega)]
          refine Finset.sum_bij (fun a ha => ZMod.unitOfCoprime a (Finset.mem_filter.mp ha).right)
            (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro a₁ ha₁ a₂ ha₂ heq
            have hval : (a₁ : ZMod L) = (a₂ : ZMod L) := by
              have := congrArg Units.val heq
              simpa [ZMod.coe_unitOfCoprime] using this
            have hmod : a₁ % L = a₂ % L := by
              have := congrArg ZMod.val hval
              simpa [ZMod.val_natCast] using this
            rw [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha₁).left),
              Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha₂).left)] at hmod
            exact hmod
          · intro u _
            have hlt : (u : ZMod L).val < L := ZMod.val_lt _
            have hcop_u : Nat.Coprime (u : ZMod L).val L := by
              rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
              exact u.isUnit
            refine ⟨(u : ZMod L).val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hcop_u⟩, ?_⟩
            ext
            rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
          · intro a ha
            have hac : Nat.Coprime a L := (Finset.mem_filter.mp ha).right
            have hbc : Nat.Coprime (b * L + a) L := by
              rw [add_comm]; rwa [Nat.coprime_add_mul_right_left]
            change (invMod p (s + 1) (b * L + a)) ^ 2 = _
            rw [invMod_eq hbc]
            have hu_eq : ZMod.unitOfCoprime (b * L + a) hbc = ZMod.unitOfCoprime a hac := by
              ext
              rw [ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, Nat.cast_add, Nat.cast_mul,
                ZMod.natCast_self, mul_zero, zero_add]
            rw [hu_eq]
        rw [Finset.sum_congr rfl hblock, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      · intro b₁ _ b₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro r h1 h2
        obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨a₂, ha₂, heq⟩ := Finset.mem_image.mp h2
        have hlt1 := Finset.mem_range.mp (Finset.mem_filter.mp ha₁).left
        have hlt2 := Finset.mem_range.mp (Finset.mem_filter.mp ha₂).left
        have hdiv1 : (b₁ * L + a₁) / L = b₁ := by
          rw [mul_comm, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt hlt1, add_zero]
        have hdiv2 : (b₂ * L + a₂) / L = b₂ := by
          rw [mul_comm, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt hlt2, add_zero]
        exact hne (by rw [← hdiv1, ← heq, hdiv2])
    rw [hU_blocks, ← mul_assoc, mul_comm (3 : ZMod L) (d : ZMod L), mul_assoc,
      sum_inv_sq_units_zmod_pow hp hp3 (s + 1), mul_zero]
  have hpair_S1 : ∀ K : ℕ, K ≤ 2 * (s + 1) →
      (2 : ZMod (p ^ K)) * (∑ r ∈ U, invMod p K r) =
        -((p * m : ℕ) : ZMod (p ^ K)) * (∑ r ∈ U, invMod p K r ^ 2) := by
    intro K hK
    set M := p ^ K
    have hq2_zero : ((p * m : ℕ) : ZMod M) ^ 2 = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      have h1 : p ^ (2 * (s + 1)) ∣ (p * m) ^ 2 := by
        rw [hd_eq, mul_pow, mul_comm 2 (s + 1), pow_mul]
        exact dvd_mul_right ((p ^ (s + 1)) ^ 2) (d ^ 2)
      exact (pow_dvd_pow p hK).trans h1
    have hinv_mem : ∀ r ∈ U, p * m - r ∈ U := by
      intro r hr
      rw [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
      have hr_lt : r < p * m := by
        by_contra hge
        have heq : r = p * m := by omega
        exact hr.right (heq ▸ dvd_mul_right p m)
      refine ⟨⟨by omega, by omega⟩, fun hdvd => hr.right ?_⟩
      have h1 : p ∣ p * m := dvd_mul_right p m
      have h2 : r = p * m - (p * m - r) := by omega
      rw [h2]
      exact Nat.dvd_sub h1 hdvd
    have hsum_flip : ∑ r ∈ U, invMod p K (p * m - r) = ∑ r ∈ U, invMod p K r := by
      refine Finset.sum_bij (fun r _ => p * m - r) hinv_mem ?_ ?_ (fun _ _ => rfl)
      · intro r₁ hr₁ r₂ hr₂ heq
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₁).left).right
        have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₂).left).right
        omega
      · intro r hr
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).left).right
        exact ⟨p * m - r, hinv_mem r hr, by omega⟩
    have hterm : ∀ r ∈ U,
        invMod p K r + invMod p K (p * m - r) =
          -((p * m : ℕ) : ZMod M) * invMod p K r ^ 2 := by
      intro r hr
      have hr' := hinv_mem r hr
      have hcr : Nat.Coprime r (p ^ K) := hcop_pow r K (hU_cop r hr)
      have hcr' : Nat.Coprime (p * m - r) (p ^ K) := hcop_pow (p * m - r) K (hU_cop _ hr')
      set u := ZMod.unitOfCoprime r hcr
      set v := ZMod.unitOfCoprime (p * m - r) hcr'
      rw [invMod_eq hcr, invMod_eq hcr']
      have huv : (u : ZMod M) + (v : ZMod M) = ((p * m : ℕ) : ZMod M) := by
        rw [ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, ← Nat.cast_add,
          Nat.add_sub_cancel' (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).left).right]
      have hmul : (u : ZMod M) ^ 2 * (v : ZMod M) *
          (((u⁻¹ : (ZMod M)ˣ) : ZMod M) + ((v⁻¹ : (ZMod M)ˣ) : ZMod M)) =
          (u : ZMod M) ^ 2 * (v : ZMod M) *
          (-((p * m : ℕ) : ZMod M) * ((u⁻¹ : (ZMod M)ˣ) : ZMod M) ^ 2) := by
        have hu1 : (u : ZMod M) * ((u⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := Units.mul_inv u
        have hv1 : (v : ZMod M) * ((v⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := Units.mul_inv v
        linear_combination (u : ZMod M) * (v : ZMod M) * hu1 + (u : ZMod M) ^ 2 * hv1 +
          (u : ZMod M) * huv +
          ((p * m : ℕ) : ZMod M) * (v : ZMod M) *
            ((u : ZMod M) * ((u⁻¹ : (ZMod M)ˣ) : ZMod M) + 1) * hu1 +
          ((p * m : ℕ) : ZMod M) * huv + hq2_zero
      exact (IsUnit.mul (IsUnit.pow 2 u.isUnit) v.isUnit).mul_left_cancel hmul
    calc (2 : ZMod M) * ∑ r ∈ U, invMod p K r
        = (∑ r ∈ U, invMod p K r) + ∑ r ∈ U, invMod p K (p * m - r) := by rw [hsum_flip, two_mul]
      _ = ∑ r ∈ U, (invMod p K r + invMod p K (p * m - r)) := (Finset.sum_add_distrib).symm
      _ = ∑ r ∈ U, (-((p * m : ℕ) : ZMod M) * invMod p K r ^ 2) := Finset.sum_congr rfl hterm
      _ = -((p * m : ℕ) : ZMod M) * ∑ r ∈ U, invMod p K r ^ 2 := (Finset.mul_sum _ _ _).symm
  have hcancel2 : ∀ (k : ℕ) (x : ZMod (p ^ k)), (2 : ZMod (p ^ k)) * x = 0 → x = 0 := by
    intro k x hx
    have hcop2 : Nat.Coprime 2 (p ^ k) :=
      Nat.Coprime.pow_right k ((hp.coprime_iff_not_dvd.mpr fun hd => by
        have := Nat.le_of_dvd (by decide) hd; omega).symm)
    have hu : IsUnit (2 : ZMod (p ^ k)) := (ZMod.isUnit_iff_coprime 2 (p ^ k)).mpr hcop2
    exact hu.mul_left_cancel (by rw [hx, mul_zero])
  have hinv_cast : ∀ {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {r : ℕ}, r ∈ U →
      ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ k₁)) (invMod p k₂ r) = invMod p k₁ r := by
    intro k₁ k₂ hle r hr
    have hc1 : Nat.Coprime r (p ^ k₁) := hcop_pow r k₁ (hU_cop r hr)
    have hc2 : Nat.Coprime r (p ^ k₂) := hcop_pow r k₂ (hU_cop r hr)
    simp only [invMod, dite_eq_left hc1, dite_eq_left hc2]
    let u1 := ZMod.unitOfCoprime r hc1
    let u2 := ZMod.unitOfCoprime r hc2
    have h1 : (u1 : ZMod (p ^ k₁)) *
        ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ k₁))
          ((u2⁻¹ : (ZMod (p ^ k₂))ˣ) : ZMod (p ^ k₂)) = 1 := by
      have hcast : ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ k₁)) (u2 : ZMod (p ^ k₂)) =
          (u1 : ZMod (p ^ k₁)) := by
        rw [ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, map_natCast]
      rw [← hcast, ← map_mul, Units.mul_inv, map_one]
    exact u1.isUnit.mul_left_cancel (by rw [h1, Units.mul_inv])
  have hS1_lift : ∀ {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂),
      ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ k₁)) (∑ r ∈ U, invMod p k₂ r) =
        ∑ r ∈ U, invMod p k₁ r := fun hle => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun r hr => hinv_cast hle hr
  have hS2_lift : ∀ {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂),
      ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ k₁)) (∑ r ∈ U, invMod p k₂ r ^ 2) =
        ∑ r ∈ U, invMod p k₁ r ^ 2 := fun hle => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun r hr => by rw [map_pow, hinv_cast hle hr]
  have hcast_zero_mul : ∀ {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (z : ZMod (p ^ k₂)),
      ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ k₁)) z = 0 →
      ((p ^ (k₂ - k₁) : ℕ) : ZMod (p ^ k₂)) * z = 0 := by
    intro k₁ k₂ hle z hz
    have : NeZero (p ^ k₂) := ⟨(pow_pos hp.pos _).ne'⟩
    have : NeZero (p ^ k₁) := ⟨(pow_pos hp.pos _).ne'⟩
    have hval : (z.val : ZMod (p ^ k₁)) = 0 := by
      rw [← map_natCast (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ k₁))),
        ZMod.natCast_zmod_val, hz]
    have hdvd : p ^ k₁ ∣ z.val := (ZMod.natCast_eq_zero_iff _ _).mp hval
    obtain ⟨w, hw⟩ := hdvd
    rw [← ZMod.natCast_zmod_val z, hw, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    refine ⟨w, ?_⟩
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  have hfrom_S2 : ∀ (k₂ k₁ : ℕ), k₁ ≤ k₂ + (s + 1) → k₂ + (s + 1) ≤ 2 * (s + 1) →
      k₁ ≤ s + 1 → k₁ ≤ k₂ →
      (∑ r ∈ U, invMod p k₂ r ^ 2) = 0 →
      (p : ℤ) ^ (k₂ + (s + 1)) ∣ P.coeff 1 ∧ (p : ℤ) ^ k₁ ∣ P.coeff 2 := by
    intro k₂ k₁ hk1 hk2 _ hk12 hS2_zero
    have hS1_zero : (∑ r ∈ U, invMod p (k₂ + (s + 1)) r) = 0 := by
      apply hcancel2 (k₂ + (s + 1))
      rw [hpair_S1 (k₂ + (s + 1)) hk2, hd_eq, Nat.cast_mul]
      set S2 := ∑ r ∈ U, invMod p (k₂ + (s + 1)) r ^ 2
      have hmul0 : ((p ^ (s + 1) : ℕ) : ZMod (p ^ (k₂ + (s + 1)))) * S2 = 0 := by
        have h := hcast_zero_mul (Nat.le_add_right k₂ (s + 1)) S2
          (by rw [hS2_lift (Nat.le_add_right k₂ (s + 1)), hS2_zero])
        simpa only [Nat.add_sub_cancel_left] using h
      rw [neg_mul, mul_right_comm, hmul0, zero_mul, neg_zero]
    have hc1_dvd : (p : ℤ) ^ (k₂ + (s + 1)) ∣ P.coeff 1 := by
      rw [← Int.natCast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
        (hmap_coeffs (k₂ + (s + 1))).left, hS1_zero, mul_zero]
    have hc2_dvd : (p : ℤ) ^ k₁ ∣ P.coeff 2 := by
      rw [← Int.natCast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      apply hcancel2 k₁
      rw [(hmap_coeffs k₁).right]
      have hS1_sub : (∑ r ∈ U, invMod p k₁ r) = 0 := by
        rw [← hS1_lift hk1, hS1_zero, map_zero]
      have hS2_sub : (∑ r ∈ U, invMod p k₁ r ^ 2) = 0 := by
        rw [← hS2_lift hk12, hS2_zero, map_zero]
      rw [hS1_sub, hS2_sub]
      ring
    exact ⟨hc1_dvd, hc2_dvd⟩
  refine ⟨?_, ?_⟩
  · intro hp5
    have hcop3 : Nat.Coprime 3 (p ^ (s + 1)) :=
      Nat.Coprime.pow_right (s + 1) ((hp.coprime_iff_not_dvd.mpr fun hd => by
        have := Nat.le_of_dvd (by decide) hd; omega).symm)
    have hS2_zero : (∑ r ∈ U, invMod p (s + 1) r ^ 2) = 0 :=
      ((ZMod.isUnit_iff_coprime 3 (p ^ (s + 1))).mpr hcop3).mul_left_cancel
        (by rw [Nat.cast_ofNat, hS2_three, mul_zero])
    have hres := hfrom_S2 (s + 1) (s + 1) (by omega) (by omega) le_rfl le_rfl hS2_zero
    have heq1 : s + 1 + (s + 1) = 2 + 2 * s := by omega
    have heq2 : s + 1 = 1 + s := by omega
    rwa [heq1, heq2] at hres
  · intro hp_eq
    have hS2_zero : (∑ r ∈ U, invMod p s r ^ 2) = 0 := by
      set z : ZMod (p ^ (s + 1)) := ∑ r ∈ U, invMod p (s + 1) r ^ 2
      have : NeZero (p ^ (s + 1)) := ⟨(pow_pos hp.pos _).ne'⟩
      have hdvd : p ^ (s + 1) ∣ 3 * z.val := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
        exact hS2_three
      have hdvd' : p ^ s ∣ z.val := by
        have hdvd2 : p * p ^ s ∣ p * z.val := by
          rw [← pow_succ']
          simpa only [hp_eq] using hdvd
        exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd2
      rw [← hS2_lift (Nat.le_succ s)]
      change ZMod.castHom (pow_dvd_pow p (Nat.le_succ s)) (ZMod (p ^ s)) z = 0
      rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_eq_zero_iff]
      exact hdvd'
    have hres := hfrom_S2 s s (by omega) (by omega) (Nat.le_succ s) le_rfl hS2_zero
    have heq1 : s + (s + 1) = 1 + 2 * s := by omega
    rw [heq1] at hres
    simpa only [hp_eq, Nat.cast_ofNat] using hres

private theorem jk_eval_sub_dvd {p m t : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {X : ℤ} (ht : (p : ℤ) ^ t ∣ X) (hst : padicValNat p m ≤ t) :
    let U : Finset ℕ := (Finset.Icc 1 (p * m)).filter (fun r => ¬ p ∣ r)
    let G : ℤ → ℤ := fun T => ∏ r ∈ U, (T + (r : ℤ))
    let s := padicValNat p m
    (5 ≤ p → (p : ℤ) ^ (3 + t + 2 * s) ∣ G ((p : ℤ) * X) - G 0) ∧
    (p = 3 → (3 : ℤ) ^ (2 + t + 2 * s) ∣ G ((3 : ℤ) * X) - G 0) := by
  dsimp only
  set U : Finset ℕ := (Finset.Icc 1 (p * m)).filter (fun r => ¬ p ∣ r)
  set P : Polynomial ℤ := ∏ r ∈ U, (Polynomial.X + Polynomial.C (r : ℤ))
  set s := padicValNat p m
  have heval_G : ∀ T : ℤ, P.eval T = ∏ r ∈ U, (T + (r : ℤ)) := fun T => by
    simp only [P, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  have hdiff : P.eval ((p : ℤ) * X) - P.eval 0 =
      ∑ j ∈ Finset.Icc 1 P.natDegree, P.coeff j * ((p : ℤ) * X) ^ j := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one]
    have hev0 : P.eval 0 = P.coeff 0 := (Polynomial.coeff_zero_eq_eval_zero P).symm
    rw [hev0, add_sub_cancel_right]
    refine Finset.sum_bij (fun j _ => j + 1) ?_ (fun _ _ _ _ h => by omega) ?_ (fun _ _ => rfl)
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  have hpx_dvd : (p : ℤ) ^ (1 + t) ∣ (p : ℤ) * X := by
    rw [pow_add, pow_one]; exact mul_dvd_mul_left (p : ℤ) ht
  have hmain : ∀ δ : ℕ, 2 ≤ δ → δ ≤ 3 → (p : ℤ) ^ (δ - 1 + 2 * s) ∣ P.coeff 1 →
      (p : ℤ) ^ (δ - 2 + s) ∣ P.coeff 2 →
      (p : ℤ) ^ (δ + t + 2 * s) ∣
        (∏ r ∈ U, ((p : ℤ) * X + (r : ℤ))) - ∏ r ∈ U, (0 + (r : ℤ)) := by
    intro δ hδ2 hδ3 hc1 hc2
    rw [← heval_G, ← heval_G, hdiff]
    refine Finset.dvd_sum fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    by_cases hj1 : j = 1
    · subst hj1
      rw [pow_one]
      have hexp : δ + t + 2 * s = (δ - 1 + 2 * s) + (1 + t) := by omega
      rw [hexp, pow_add]
      exact mul_dvd_mul hc1 hpx_dvd
    · by_cases hj2 : j = 2
      · subst hj2
        have hpx2 : (p : ℤ) ^ (2 + 2 * t) ∣ ((p : ℤ) * X) ^ 2 := by
          have := pow_dvd_pow_of_dvd hpx_dvd 2
          rwa [← pow_mul, show (1 + t) * 2 = 2 + 2 * t by omega] at this
        have hmul := mul_dvd_mul hc2 hpx2
        rw [← pow_add] at hmul
        exact (pow_dvd_pow (p : ℤ) (by omega : δ + t + 2 * s ≤ δ - 2 + s + (2 + 2 * t))).trans hmul
      · have hj3 : 3 ≤ j := by omega
        have hpxj : (p : ℤ) ^ ((1 + t) * j) ∣ ((p : ℤ) * X) ^ j := by
          have := pow_dvd_pow_of_dvd hpx_dvd j
          rwa [← pow_mul] at this
        have hle : δ + t + 2 * s ≤ (1 + t) * j :=
          le_trans (by omega : δ + t + 2 * s ≤ (1 + t) * 3) (Nat.mul_le_mul_left (1 + t) hj3)
        exact dvd_mul_of_dvd_right ((pow_dvd_pow (p : ℤ) hle).trans hpxj) _
  obtain ⟨h5, h3⟩ := jk_coeff_dvd hp hp3
  refine ⟨fun hp5 => ?_, fun hp_eq => ?_⟩
  · obtain ⟨hc1, hc2⟩ := h5 hp5
    exact hmain 3 (by decide) le_rfl hc1 hc2
  · subst hp_eq
    obtain ⟨hc1, hc2⟩ := h3 rfl
    have hc1' : ((3 : ℕ) : ℤ) ^ (2 - 1 + 2 * s) ∣ P.coeff 1 := by
      simpa only [Nat.cast_ofNat] using hc1
    have hc2' : ((3 : ℕ) : ℤ) ^ (2 - 2 + s) ∣ P.coeff 2 := by
      simpa only [tsub_self, zero_add, Nat.cast_ofNat] using hc2
    simpa only [Nat.cast_ofNat] using hmain 2 le_rfl (by decide) hc1' hc2'

private theorem prod_Icc_mul_split {p : ℕ} (hp : p.Prime) (m : ℕ) (f : ℕ → ℕ) :
    ∏ r ∈ Finset.Icc 1 (p * m), f r =
      (∏ j ∈ Finset.Icc 1 m, f (p * j)) *
        ∏ r ∈ (Finset.Icc 1 (p * m)).filter (fun r => ¬ p ∣ r), f r := by
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (p * m)) (fun r => p ∣ r)]
  congr 1
  symm
  refine Finset.prod_bij (fun j _ => p * j) ?_
    (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h) ?_ (fun _ _ => rfl)
  · intro j hj
    rw [Finset.mem_Icc] at hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hp.pos hj.left,
      Nat.mul_le_mul_left p hj.right⟩, dvd_mul_right p j⟩
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_Icc] at hr
    obtain ⟨j, rfl⟩ := hr.right
    have hj_pos : 1 ≤ j := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hr; omega
    exact ⟨j, Finset.mem_Icc.mpr ⟨hj_pos, Nat.le_of_mul_le_mul_left hr.left.right hp.pos⟩, rfl⟩

private theorem choose_add_mul_factorial (x y : ℕ) :
    (x + y).choose y * y.factorial = ∏ r ∈ Finset.Icc 1 y, (x + r) := by
  induction y with
  | zero =>
    simp only [add_zero, Nat.choose_zero_right, Nat.factorial_zero, mul_one,
      show Finset.Icc 1 0 = ∅ by rfl, Finset.prod_empty]
  | succ y ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos y), ← ih, Nat.factorial_succ]
    have h1 : (x + (y + 1)).choose (y + 1) * (y + 1) = (x + y + 1) * (x + y).choose y := by
      rw [show x + (y + 1) = x + y + 1 by omega]
      exact (Nat.add_one_mul_choose_eq (x + y) y).symm
    calc (x + (y + 1)).choose (y + 1) * ((y + 1) * y.factorial)
        = ((x + (y + 1)).choose (y + 1) * (y + 1)) * y.factorial := by ring
      _ = (x + y + 1) * (x + y).choose y * y.factorial := by rw [h1]
      _ = (x + y).choose y * y.factorial * (x + (y + 1)) := by ring

private theorem factorial_mul_split {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (p * m).factorial =
      p ^ m * m.factorial * ∏ r ∈ (Finset.Icc 1 (p * m)).filter (fun r => ¬ p ∣ r), r := by
  have hprod_Icc : ∀ k : ℕ, k.factorial = ∏ r ∈ Finset.Icc 1 k, r := fun k => by
    simpa only [zero_add, Nat.choose_self, one_mul] using choose_add_mul_factorial 0 k
  rw [hprod_Icc (p * m), prod_Icc_mul_split hp m (fun r => r)]
  congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
    ← hprod_Icc m]

private theorem choose_scaled_identity_one {p a b : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hba : b ≤ a) :
    let U : Finset ℕ := (Finset.Icc 1 (p * b)).filter (fun r => ¬ p ∣ r)
    let E : ℤ := ∏ r ∈ U, (r : ℤ)
    E * (((p * a).choose (p * b) : ℤ) - (a.choose b : ℤ)) =
      (a.choose b : ℤ) * ((∏ r ∈ U, (-(p * a : ℤ) + (r : ℤ))) - ∏ r ∈ U, (0 + (r : ℤ))) := by
  dsimp only
  set U : Finset ℕ := (Finset.Icc 1 (p * b)).filter (fun r => ¬ p ∣ r)
  have hdesc : ∀ n k : ℕ, n.choose k * k.factorial = ∏ j ∈ Finset.range k, (n - j) := by
    intro n k
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  have hrange_split : ∏ j ∈ Finset.range (p * b), (p * a - j) =
      (p ^ b * ∏ j ∈ Finset.range b, (a - j)) * ∏ r ∈ U, (p * a - r) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (p * b)) (fun j => p ∣ j)]
    congr 1
    · have hp_pow : p ^ b = ∏ _j ∈ Finset.range b, p := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hp_pow, ← Finset.prod_mul_distrib]
      symm
      refine Finset.prod_bij (fun j _ => p * j) ?_
        (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h) ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_left hj hp.pos),
          dvd_mul_right p j⟩
      · intro j hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        obtain ⟨k, rfl⟩ := hj.right
        exact ⟨k, Finset.mem_range.mpr (Nat.lt_of_mul_lt_mul_left hj.left), rfl⟩
      · intro j _; rw [Nat.mul_sub_left_distrib]
    · congr 1
      ext r
      simp only [U, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      constructor
      · intro ⟨hlt, hndvd⟩
        refine ⟨⟨?_, Nat.le_of_lt hlt⟩, hndvd⟩
        rcases Nat.eq_zero_or_pos r with rfl | h
        · exact absurd (dvd_zero p) hndvd
        · exact h
      · intro ⟨⟨_, hle⟩, hndvd⟩
        refine ⟨?_, hndvd⟩
        by_contra hge
        have heq : r = p * b := by omega
        exact hndvd (heq ▸ dvd_mul_right p b)
  have hnat_eq : (p * a).choose (p * b) * ∏ r ∈ U, r = a.choose b * ∏ r ∈ U, (p * a - r) := by
    have hpos : 0 < p ^ b * b.factorial := mul_pos (pow_pos hp.pos b) (Nat.factorial_pos b)
    refine Nat.eq_of_mul_eq_mul_left hpos ?_
    calc p ^ b * b.factorial * ((p * a).choose (p * b) * ∏ r ∈ U, r)
        = (p * a).choose (p * b) * (p ^ b * b.factorial * ∏ r ∈ U, r) := by ring
      _ = (p * a).choose (p * b) * (p * b).factorial := by rw [← factorial_mul_split hp b]
      _ = ∏ j ∈ Finset.range (p * b), (p * a - j) := hdesc _ _
      _ = (p ^ b * ∏ j ∈ Finset.range b, (a - j)) * ∏ r ∈ U, (p * a - r) := hrange_split
      _ = p ^ b * (a.choose b * b.factorial) * ∏ r ∈ U, (p * a - r) := by rw [← hdesc a b]
      _ = p ^ b * b.factorial * (a.choose b * ∏ r ∈ U, (p * a - r)) := by ring
  have hU_card : U.card = (p - 1) * b := by
    have h1 :=
      Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 (p * b)) (p := fun r => p ∣ r)
    have hdiv_card : ((Finset.Icc 1 (p * b)).filter (fun r => p ∣ r)).card = b := by
      have : (Finset.Icc 1 (p * b)).filter (fun r => p ∣ r) =
          (Finset.Icc 1 b).image (fun j => p * j) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · intro ⟨⟨hr1, hrpb⟩, ⟨j, hj⟩⟩
          have hj_pos : 1 ≤ j := by
            by_contra h0
            have hj0 : j = 0 := by omega
            rw [hj0, mul_zero] at hj
            omega
          exact ⟨j, ⟨hj_pos, Nat.le_of_mul_le_mul_left (hj ▸ hrpb) hp.pos⟩, hj.symm⟩
        · rintro ⟨j, ⟨hj1, hjb⟩, rfl⟩
          exact ⟨⟨Nat.mul_pos hp.pos hj1, Nat.mul_le_mul_left p hjb⟩, dvd_mul_right p j⟩
      rw [this, Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
        Nat.card_Icc, Nat.add_sub_cancel]
    have htot : (Finset.Icc 1 (p * b)).card = p * b := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    have hsub : p * b = b + (p - 1) * b := by
      rw [add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_le]
    have hU_sum : b + U.card = p * b := by simpa only [U, hdiv_card, htot] using h1
    omega
  have hU_even : Even U.card := by
    rw [hU_card]
    have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
    obtain ⟨t, ht⟩ := hp_odd
    refine ⟨t * b, ?_⟩
    have hp1 : p - 1 = 2 * t := by omega
    rw [hp1]; ring
  have hsign : (∏ r ∈ U, (((p * a - r : ℕ) : ℤ))) = ∏ r ∈ U, (-(p * a : ℤ) + (r : ℤ)) := by
    have h1 : ∀ r ∈ U, (((p * a - r : ℕ) : ℤ)) = (-1 : ℤ) * (-(p * a : ℤ) + (r : ℤ)) := by
      intro r hr
      have hle : r ≤ p * a := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).left).right.trans
        (Nat.mul_le_mul_left p hba)
      rw [Nat.cast_sub hle, Nat.cast_mul]; ring
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const,
      hU_even.neg_one_pow, one_mul]
  have hint := congrArg (Nat.cast : ℕ → ℤ) hnat_eq
  simp only [Nat.cast_mul, Nat.cast_prod] at hint
  rw [hsign] at hint
  have hzero : (∏ r ∈ U, ((0 : ℤ) + (r : ℤ))) = ∏ r ∈ U, (r : ℤ) := by simp only [zero_add]
  rw [hzero]
  linear_combination hint

private theorem choose_scaled_identity_two {p a b : ℕ} (hp : p.Prime) (hba : b ≤ a) :
    let c := a - b
    let U : Finset ℕ := (Finset.Icc 1 (p * c)).filter (fun r => ¬ p ∣ r)
    let E : ℤ := ∏ r ∈ U, (r : ℤ)
    a.choose b ≤ (p * a).choose (p * b) ∧
    E * (((p * a).choose (p * b) : ℤ) - (a.choose b : ℤ)) =
      (a.choose b : ℤ) * ((∏ r ∈ U, ((p * b : ℤ) + (r : ℤ))) - ∏ r ∈ U, (0 + (r : ℤ))) := by
  dsimp only
  set c := a - b
  have ha : b + c = a := Nat.add_sub_of_le hba
  set U : Finset ℕ := (Finset.Icc 1 (p * c)).filter (fun r => ¬ p ∣ r)
  have hIcc_split : ∏ r ∈ Finset.Icc 1 (p * c), (p * b + r) =
      (p ^ c * ∏ j ∈ Finset.Icc 1 c, (b + j)) * ∏ r ∈ U, (p * b + r) := by
    rw [prod_Icc_mul_split hp c (fun r => p * b + r)]
    congr 1
    have hmul : ∀ j ∈ Finset.Icc 1 c, p * b + p * j = p * (b + j) :=
      fun j _ => (Nat.mul_add p b j).symm
    rw [Finset.prod_congr rfl hmul, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
      Nat.add_sub_cancel]
  have hsymm : (p * a).choose (p * b) = (p * b + p * c).choose (p * c) := by
    have hpa : p * b + p * c = p * a := by rw [← Nat.mul_add, ha]
    rw [hpa, ← Nat.choose_symm (Nat.mul_le_mul_left p hba), ← Nat.mul_sub_left_distrib]
  have hsymm0 : a.choose b = (b + c).choose c := by
    rw [ha, ← Nat.choose_symm hba]
  have hnat_eq : (p * a).choose (p * b) * ∏ r ∈ U, r = a.choose b * ∏ r ∈ U, (p * b + r) := by
    have hpos : 0 < p ^ c * c.factorial := mul_pos (pow_pos hp.pos c) (Nat.factorial_pos c)
    refine Nat.eq_of_mul_eq_mul_left hpos ?_
    calc p ^ c * c.factorial * ((p * a).choose (p * b) * ∏ r ∈ U, r)
        = (p * b + p * c).choose (p * c) * (p ^ c * c.factorial * ∏ r ∈ U, r) := by
          rw [hsymm]; ring
      _ = (p * b + p * c).choose (p * c) * (p * c).factorial := by rw [← factorial_mul_split hp c]
      _ = ∏ r ∈ Finset.Icc 1 (p * c), (p * b + r) := choose_add_mul_factorial (p * b) (p * c)
      _ = (p ^ c * ∏ j ∈ Finset.Icc 1 c, (b + j)) * ∏ r ∈ U, (p * b + r) := hIcc_split
      _ = p ^ c * ((b + c).choose c * c.factorial) * ∏ r ∈ U, (p * b + r) := by
          rw [← choose_add_mul_factorial b c]
      _ = p ^ c * c.factorial * (a.choose b * ∏ r ∈ U, (p * b + r)) := by rw [← hsymm0]; ring
  have hE_pos : 0 < ∏ r ∈ U, r :=
    Finset.prod_pos fun r hr => (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).left).left
  have hle : a.choose b ≤ (p * a).choose (p * b) := by
    refine Nat.le_of_mul_le_mul_right ?_ hE_pos
    rw [hnat_eq]
    exact Nat.mul_le_mul_left _ (Finset.prod_le_prod fun r _ => Nat.le_add_left r (p * b))
  refine ⟨hle, ?_⟩
  have hint := congrArg (Nat.cast : ℕ → ℤ) hnat_eq
  simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add] at hint
  have hzero : (∏ r ∈ U, ((0 : ℤ) + (r : ℤ))) = ∏ r ∈ U, (r : ℤ) := by simp only [zero_add]
  rw [hzero]
  linear_combination hint

private theorem padicValNat_add_min_eq {p b c : ℕ} (hp : p.Prime) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    (padicValNat p b ≤ padicValNat p (b + c) ∧ padicValNat p b = padicValNat p c) ∨
    (padicValNat p c ≤ padicValNat p b ∧ padicValNat p c = padicValNat p (b + c)) ∨
    (padicValNat p (b + c) ≤ padicValNat p c ∧ padicValNat p (b + c) = padicValNat p b) := by
  have hdvd_iff : ∀ (x k : ℕ), 1 ≤ x → (p ^ k ∣ x ↔ k ≤ padicValNat p x) := fun x k hx => by
    rw [Nat.padicValNat_def]
    exact Nat.pow_dvd_iff_le_multiplicity hp.ne_one (by omega)
  have hmin_eq : ∀ (x y : ℕ), 1 ≤ x → 1 ≤ y → padicValNat p x < padicValNat p y →
      padicValNat p (x + y) = padicValNat p x := by
    intro x y hx hy hlt
    apply le_antisymm
    · by_contra hgt
      have h1 : p ^ (padicValNat p x + 1) ∣ x + y := (hdvd_iff (x + y) _ (by omega)).mpr (by omega)
      have h2 : p ^ (padicValNat p x + 1) ∣ y := (hdvd_iff y _ hy).mpr (by omega)
      have h3 : p ^ (padicValNat p x + 1) ∣ x := by
        simpa only [Nat.add_sub_cancel] using Nat.dvd_sub h1 h2
      have := (hdvd_iff x _ hx).mp h3
      omega
    · rw [← hdvd_iff (x + y) _ (by omega)]
      exact Nat.dvd_add ((hdvd_iff x _ hx).mpr le_rfl) ((hdvd_iff y _ hy).mpr (by omega))
  by_cases hbc : padicValNat p b = padicValNat p c
  · left
    refine ⟨?_, hbc⟩
    rw [← hdvd_iff (b + c) (padicValNat p b) (by omega)]
    exact Nat.dvd_add ((hdvd_iff b _ hb).mpr le_rfl) ((hdvd_iff c _ hc).mpr (by omega))
  · by_cases hlt : padicValNat p b < padicValNat p c
    · right; right
      have heq := hmin_eq b c hb hc hlt
      exact ⟨by omega, heq⟩
    · right; left
      have heq : padicValNat p (b + c) = padicValNat p c := by
        rw [add_comm]
        exact hmin_eq c b hc hb (by omega)
      exact ⟨by omega, heq.symm⟩

/-- E. Jacobsthal (1952) and G. S. Kazandzidis's (1968) valuation-boosted binomial supercongruence:
for every prime `p ≥ 5` and all `1 ≤ b < a`, `C(p a, p b) - C(a, b)` is divisible by
`p ^ (3 + v_p(a) + v_p(b) + v_p(a - b) + v_p(C(a, b)))`; for `p = 3` it is divisible by
`3 ^ (2 + v_3(a) + v_3(b) + v_3(a - b) + v_3(C(a, b)))`, and `3 ^ 3` fails at `(a, b) = (2, 1)`. -/
theorem jacobsthal_kazandzidis_choose_dvd :
    (∀ p a b : ℕ, p.Prime → 5 ≤ p → 1 ≤ b → b < a →
        p ^ (3 + padicValNat p a + padicValNat p b + padicValNat p (a - b) +
            padicValNat p (a.choose b)) ∣
          (p * a).choose (p * b) - a.choose b) ∧
      (∀ a b : ℕ, 1 ≤ b → b < a →
        3 ^ (2 + padicValNat 3 a + padicValNat 3 b + padicValNat 3 (a - b) +
            padicValNat 3 (a.choose b)) ∣
          (3 * a).choose (3 * b) - a.choose b) ∧
      ¬ 3 ^ 3 ∣ (3 * 2).choose (3 * 1) - (2 : ℕ).choose 1 := by
  have hcore : ∀ (p a b δ : ℕ), p.Prime → 3 ≤ p → (5 ≤ p ∧ δ = 3 ∨ p = 3 ∧ δ = 2) →
      1 ≤ b → b < a →
      p ^ (δ + padicValNat p a + padicValNat p b + padicValNat p (a - b) +
          padicValNat p (a.choose b)) ∣
        (p * a).choose (p * b) - a.choose b := by
    intro p a b δ hp hp3 hδ hb hba
    set c := a - b
    have hc : 1 ≤ c := by omega
    have ha : b + c = a := Nat.add_sub_of_le (Nat.le_of_lt hba)
    have hpow_int : ∀ x : ℕ, (p : ℤ) ^ padicValNat p x ∣ (x : ℤ) := fun x => by
      exact_mod_cast pow_padicValNat_dvd_self p x
    have hle_ch : a.choose b ≤ (p * a).choose (p * b) :=
      (choose_scaled_identity_two hp (Nat.le_of_lt hba)).left
    have hfinish : ∀ (m : ℕ) (X : ℤ) (t : ℕ),
        (p : ℤ) ^ t ∣ X → padicValNat p m ≤ t →
        t + 2 * padicValNat p m = padicValNat p a + padicValNat p b + padicValNat p c →
        (∏ r ∈ (Finset.Icc 1 (p * m)).filter (fun r => ¬ p ∣ r), (r : ℤ)) *
          (((p * a).choose (p * b) : ℤ) - (a.choose b : ℤ)) =
        (a.choose b : ℤ) *
          ((∏ r ∈ (Finset.Icc 1 (p * m)).filter (fun r => ¬ p ∣ r), ((p : ℤ) * X + (r : ℤ))) -
           ∏ r ∈ (Finset.Icc 1 (p * m)).filter (fun r => ¬ p ∣ r), (0 + (r : ℤ))) →
        p ^ (δ + padicValNat p a + padicValNat p b + padicValNat p c +
            padicValNat p (a.choose b)) ∣
          (p * a).choose (p * b) - a.choose b := by
      intro m X t hX hst hsum hid
      set U := (Finset.Icc 1 (p * m)).filter (fun r => ¬ p ∣ r)
      have hG : (p : ℤ) ^ (δ + t + 2 * padicValNat p m) ∣
          (∏ r ∈ U, ((p : ℤ) * X + (r : ℤ))) - ∏ r ∈ U, (0 + (r : ℤ)) := by
        obtain ⟨h5, h3⟩ := jk_eval_sub_dvd hp hp3 hX hst
        rcases hδ with ⟨hp5, rfl⟩ | ⟨rfl, rfl⟩
        · exact h5 hp5
        · exact h3 rfl
      have hprod_dvd : (p : ℤ) ^ (δ + padicValNat p a + padicValNat p b + padicValNat p c +
            padicValNat p (a.choose b)) ∣
          (∏ r ∈ U, (r : ℤ)) * (((p * a).choose (p * b) : ℤ) - (a.choose b : ℤ)) := by
        rw [hid]
        have hexp : δ + padicValNat p a + padicValNat p b + padicValNat p c +
            padicValNat p (a.choose b) =
            padicValNat p (a.choose b) + (δ + t + 2 * padicValNat p m) := by omega
        rw [hexp, pow_add]
        exact mul_dvd_mul (hpow_int (a.choose b)) hG
      have hsub_cast : (((p * a).choose (p * b) - a.choose b : ℕ) : ℤ) =
          ((p * a).choose (p * b) : ℤ) - (a.choose b : ℤ) := Nat.cast_sub hle_ch
      rw [← hsub_cast, ← Nat.cast_prod, ← Nat.cast_mul, ← Int.natCast_pow,
        Int.natCast_dvd_natCast] at hprod_dvd
      have hE_cop : Nat.Coprime (∏ r ∈ U, r) p :=
        Nat.Coprime.prod_left fun r hr =>
          (hp.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hr).right).symm
      exact (Nat.Coprime.pow_left _ hE_cop.symm).dvd_of_dvd_mul_left hprod_dvd
    have htri := padicValNat_add_min_eq hp hb hc
    rw [ha] at htri
    rcases htri with ⟨hle, heq⟩ | ⟨hle, heq⟩ | ⟨hle, heq⟩
    · refine hfinish b (-(a : ℤ)) (padicValNat p a) (dvd_neg.mpr (hpow_int a)) hle (by omega) ?_
      have hid := choose_scaled_identity_one hp hp3 (Nat.le_of_lt hba)
      simpa only [mul_neg, ← Int.natCast_mul] using hid
    · refine hfinish c (b : ℤ) (padicValNat p b) (hpow_int b) hle (by omega) ?_
      have hid := (choose_scaled_identity_two hp (Nat.le_of_lt hba)).right
      simpa only [← Int.natCast_mul] using hid
    · have hid := (choose_scaled_identity_two hp (Nat.sub_le a b)).right
      have hac : a - c = b := by omega
      have hsym1 : a.choose c = a.choose b := Nat.choose_symm (Nat.le_of_lt hba)
      have hsym2 : (p * a).choose (p * c) = (p * a).choose (p * b) := by
        have h1 := Nat.choose_symm (Nat.mul_le_mul_left p (Nat.le_of_lt hba))
        rw [← Nat.mul_sub_left_distrib] at h1
        exact h1
      rw [hac, hsym1, hsym2] at hid
      refine hfinish b (c : ℤ) (padicValNat p c) (hpow_int c) (by omega) (by omega) ?_
      simpa only [← Int.natCast_mul] using hid
  refine ⟨fun p a b hp hp5 hb hba => hcore p a b 3 hp (by omega) (Or.inl ⟨hp5, rfl⟩) hb hba,
    fun a b hb hba => hcore 3 a b 2 Nat.prime_three le_rfl (Or.inr ⟨rfl, rfl⟩) hb hba,
    by decide⟩

/-! ### 2. Three-term primorial, Bertrand–Chebyshev, Ramanujan `2`-primes, and Sylvester–Schur -/

private def hansonH (n : ℕ) : ℕ :=
  n.factorial / ((n / 2).factorial * (n / 3).factorial * (n / 6).factorial)

private theorem hansonH_dvd_factorial (n : ℕ) :
    (n / 2).factorial * (n / 3).factorial * (n / 6).factorial ∣ n.factorial := by
  have hd_ne : (n / 2).factorial * (n / 3).factorial * (n / 6).factorial ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _)
  rw [← Nat.factorization_le_iff_dvd hd_ne (Nat.factorial_ne_zero n)]
  intro p
  by_cases hp : p.Prime
  · have hb : Nat.log p n < n + 1 := Nat.lt_succ_of_le (Nat.log_le_self p n)
    have hlog_le : ∀ d : ℕ, 1 ≤ d → Nat.log p (n / d) < n + 1 := fun d _ =>
      lt_of_le_of_lt (Nat.log_mono_right (Nat.div_le_self n d)) hb
    rw [Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
        (Nat.factorial_ne_zero _),
      Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
    simp only [Finsupp.add_apply, Nat.factorization_factorial hp hb,
      Nat.factorization_factorial hp (hlog_le 2 (by decide)),
      Nat.factorization_factorial hp (hlog_le 3 (by decide)),
      Nat.factorization_factorial hp (hlog_le 6 (by decide)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
      mul_comm 2, mul_comm 3, mul_comm 6,
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    omega
  · simp only [Nat.factorization_eq_zero_of_not_prime _ hp, le_rfl]

private theorem hansonH_mul_denom (n : ℕ) :
    hansonH n * ((n / 2).factorial * (n / 3).factorial * (n / 6).factorial) = n.factorial :=
  Nat.div_mul_cancel (hansonH_dvd_factorial n)

private theorem hansonH_pos (n : ℕ) : 0 < hansonH n := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have hmul := hansonH_mul_denom n
  rw [h0, zero_mul] at hmul
  exact Nat.factorial_ne_zero n hmul.symm

private theorem prime_dvd_hansonH {n p : ℕ} (hp : p.Prime) (h1 : n / 6 < p) (h2 : p ≤ n) :
    p ∣ hansonH n := by
  have hd_ne : (n / 2).factorial * (n / 3).factorial * (n / 6).factorial ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _)
  have hH_ne : hansonH n ≠ 0 := (hansonH_pos n).ne'
  rw [Nat.Prime.dvd_iff_one_le_factorization hp hH_ne]
  have hmul_fac : (hansonH n).factorization p +
      ((n / 2).factorial * (n / 3).factorial * (n / 6).factorial).factorization p =
      n.factorial.factorization p := by
    have := congrArg (fun x : ℕ => x.factorization p) (hansonH_mul_denom n)
    rwa [Nat.factorization_mul hH_ne hd_ne, Finsupp.add_apply] at this
  have hb : Nat.log p n < n + 1 := Nat.lt_succ_of_le (Nat.log_le_self p n)
  have hlog_le : ∀ d : ℕ, 1 ≤ d → Nat.log p (n / d) < n + 1 := fun d _ =>
    lt_of_le_of_lt (Nat.log_mono_right (Nat.div_le_self n d)) hb
  have hlt : ((n / 2).factorial * (n / 3).factorial * (n / 6).factorial).factorization p <
      n.factorial.factorization p := by
    rw [Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
        (Nat.factorial_ne_zero _),
      Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
    simp only [Finsupp.add_apply, Nat.factorization_factorial hp hb,
      Nat.factorization_factorial hp (hlog_le 2 (by decide)),
      Nat.factorization_factorial hp (hlog_le 3 (by decide)),
      Nat.factorization_factorial hp (hlog_le 6 (by decide)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, ?_⟩
    · rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
        mul_comm 2, mul_comm 3, mul_comm 6,
        ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      omega
    · simp only [pow_one]
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
        mul_comm 2 p, mul_comm 3 p, mul_comm 6 p,
        ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      set q := n / p
      have hq1 : 1 ≤ q := Nat.div_pos h2 hp.pos
      have hq5 : q ≤ 5 := by
        by_contra hgt
        have h6 : p * 6 ≤ n :=
          (Nat.mul_le_mul_left p (show 6 ≤ q by omega)).trans (Nat.mul_div_le n p)
        have := (Nat.le_div_iff_mul_le (by decide : 0 < 6)).mpr h6
        omega
      omega
  omega

private theorem primorial_le_mul_hansonH (n : ℕ) :
    primorial n ≤ primorial (n / 6) * hansonH n := by
  let S := (Finset.range (n + 1)).filter Nat.Prime
  let S₁ := S.filter (fun p => p ≤ n / 6)
  let S₂ := S.filter (fun p => ¬ p ≤ n / 6)
  have hS₁ : S₁ = (Finset.range (n / 6 + 1)).filter Nat.Prime := by
    ext p
    simp only [S₁, S, Finset.mem_filter, Finset.mem_range]
    have hle : n / 6 ≤ n := Nat.div_le_self n 6
    constructor
    · rintro ⟨⟨_, hp⟩, h1⟩; exact ⟨by omega, hp⟩
    · rintro ⟨h1, hp⟩; exact ⟨⟨by omega, hp⟩, by omega⟩
  have hsplit : primorial n = primorial (n / 6) * ∏ p ∈ S₂, p := by
    change ∏ p ∈ S, p = (∏ p ∈ (Finset.range (n / 6 + 1)).filter Nat.Prime, p) * ∏ p ∈ S₂, p
    rw [← hS₁, Finset.prod_filter_mul_prod_filter_not S (fun p => p ≤ n / 6)]
  have hdvd_prod : (∏ p ∈ S₂, p) ∣ hansonH n := by
    have haux : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ∣ hansonH n) → (∏ p ∈ T, p) ∣ hansonH n := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; exact one_dvd _
      | insert a s ha ih =>
        intro hT
        rw [Finset.prod_insert ha]
        have ha' := hT a (Finset.mem_insert_self a s)
        have hs' := ih fun p hp => hT p (Finset.mem_insert_of_mem hp)
        have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
          Nat.Coprime.prod_right fun p hp =>
            (Nat.coprime_primes ha'.left (hT p (Finset.mem_insert_of_mem hp)).left).mpr
              fun heq => ha (heq ▸ hp)
        exact hcop.mul_dvd_of_dvd_of_dvd ha'.right hs'
    refine haux S₂ fun p hp => ?_
    have hp1 := Finset.mem_filter.mp hp
    have hp2 := Finset.mem_filter.mp hp1.left
    exact ⟨hp2.right, prime_dvd_hansonH hp2.right (by omega)
      (by have := Finset.mem_range.mp hp2.left; omega)⟩
  rw [hsplit]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (hansonH_pos n) hdvd_prod)

private theorem hansonH_step_le {n c₁ c₂ : ℕ}
    (hpoly : c₁ * ((n + 6) * (n + 5) * (n + 4) * (n + 3) * (n + 2) * (n + 1)) ≤
      432 * c₂ * ((n / 2 + 3) * (n / 2 + 2) * (n / 2 + 1) *
        ((n / 3 + 2) * (n / 3 + 1) * (n / 6 + 1)))) :
    c₁ * hansonH (n + 6) ≤ 432 * c₂ * hansonH n := by
  set a := n / 2
  set b := n / 3
  set t := n / 6
  have hmul1 : hansonH (n + 6) * ((a + 3).factorial * (b + 2).factorial * (t + 1).factorial) =
      (n + 6).factorial := by
    simpa only [show (n + 6) / 2 = a + 3 by omega, show (n + 6) / 3 = b + 2 by omega,
      show (n + 6) / 6 = t + 1 by omega] using hansonH_mul_denom (n + 6)
  have hmul0 : hansonH n * (a.factorial * b.factorial * t.factorial) = n.factorial :=
    hansonH_mul_denom n
  have hpos : 0 < (a + 3).factorial * (b + 2).factorial * (t + 1).factorial *
      (a.factorial * b.factorial * t.factorial) :=
    mul_pos (mul_pos (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _))
      (mul_pos (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _))
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  have hf6 : (n + 6).factorial =
      (n + 6) * (n + 5) * (n + 4) * (n + 3) * (n + 2) * (n + 1) * n.factorial := by
    simp only [Nat.factorial_succ]; ring
  have hf3 : (a + 3).factorial = (a + 3) * (a + 2) * (a + 1) * a.factorial := by
    simp only [Nat.factorial_succ]; ring
  have hf2 : (b + 2).factorial = (b + 2) * (b + 1) * b.factorial := by
    simp only [Nat.factorial_succ]; ring
  have hf1 : (t + 1).factorial = (t + 1) * t.factorial := Nat.factorial_succ t
  calc c₁ * hansonH (n + 6) * ((a + 3).factorial * (b + 2).factorial * (t + 1).factorial *
          (a.factorial * b.factorial * t.factorial))
      = c₁ * (hansonH (n + 6) * ((a + 3).factorial * (b + 2).factorial * (t + 1).factorial)) *
          (a.factorial * b.factorial * t.factorial) := by ac_rfl
    _ = c₁ * ((n + 6) * (n + 5) * (n + 4) * (n + 3) * (n + 2) * (n + 1)) *
          (n.factorial * (a.factorial * b.factorial * t.factorial)) := by rw [hmul1, hf6]; ac_rfl
    _ ≤ 432 * c₂ * ((a + 3) * (a + 2) * (a + 1) * ((b + 2) * (b + 1) * (t + 1))) *
          (n.factorial * (a.factorial * b.factorial * t.factorial)) := Nat.mul_le_mul_right _ hpoly
    _ = 432 * c₂ * (hansonH n * (a.factorial * b.factorial * t.factorial)) *
          ((a + 3).factorial * (b + 2).factorial * (t + 1).factorial) := by
          rw [hf3, hf2, hf1, ← hmul0]; ac_rfl
    _ = _ := by ac_rfl

private theorem hansonH_six_mul_bound (q : ℕ) : (6 * q + 1) * hansonH (6 * q) ≤ 432 ^ q := by
  induction q with
  | zero => decide
  | succ q ih =>
    have hsq : (6 * q + 7) * (6 * q + 5) ≤ (6 * q + 6) * (6 * q + 6) :=
      le_trans (Nat.le_add_right _ 1) (le_of_eq (by ring))
    have hstep : (6 * q + 7) * hansonH (6 * q + 6) ≤ 432 * (6 * q + 1) * hansonH (6 * q) := by
      refine hansonH_step_le ?_
      rw [show (6 * q) / 2 = 3 * q by omega, show (6 * q) / 3 = 2 * q by omega,
        show (6 * q) / 6 = q by omega]
      exact (le_of_eq (by ring)).trans ((Nat.mul_le_mul_right
        ((6 * q + 1) * (6 * q + 6) * (6 * q + 4) * (6 * q + 3) * (6 * q + 2)) hsq).trans
        (le_of_eq (by ring)))
    calc (6 * (q + 1) + 1) * hansonH (6 * (q + 1))
        = (6 * q + 7) * hansonH (6 * q + 6) := by rw [show 6 * (q + 1) = 6 * q + 6 by omega]
      _ ≤ 432 * ((6 * q + 1) * hansonH (6 * q)) := by rw [← mul_assoc]; exact hstep
      _ ≤ 432 * 432 ^ q := Nat.mul_le_mul_left 432 ih
      _ = 432 ^ (q + 1) := (pow_succ' 432 q).symm

private theorem hansonH_rem_pow_six_lt {q r : ℕ} (hr1 : 1 ≤ r) (hr4 : r ≤ 4) :
    hansonH (6 * q + r) ^ 6 < 432 ^ (6 * q + r) := by
  have hstep : ∀ t : ℕ, hansonH (6 * t + r + 6) ≤ 432 * hansonH (6 * t + r) := by
    intro t
    have hsq : (6 * t + 7) * (6 * t + 5) ≤ (6 * t + 6) * (6 * t + 6) :=
      le_trans (Nat.le_add_right _ 1) (le_of_eq (by ring))
    have h := hansonH_step_le (n := 6 * t + r) (c₁ := 1) (c₂ := 1) ?_
    · simpa only [one_mul, mul_one] using h
    · rw [show (6 * t + r) / 2 = 3 * t + r / 2 by omega,
        show (6 * t + r) / 3 = 2 * t + r / 3 by omega, show (6 * t + r) / 6 = t by omega]
      interval_cases r
      · exact (le_of_eq (by ring)).trans ((Nat.mul_le_mul_right
          ((6 * t + 6) * (6 * t + 4) * (6 * t + 3) * (6 * t + 2)) hsq).trans (le_of_eq (by ring)))
      · exact (le_of_eq (by ring)).trans ((Nat.mul_le_mul_right
          ((6 * t + 8) * (6 * t + 6) * (6 * t + 4) * (6 * t + 3)) hsq).trans (le_of_eq (by ring)))
      · exact (le_of_eq (by ring)).trans ((Nat.mul_le_mul_right
          ((6 * t + 9) * (6 * t + 8) * (6 * t + 6) * (6 * t + 4)) hsq).trans (le_of_eq (by ring)))
      · exact (le_of_eq (by ring)).trans ((Nat.mul_le_mul_right
          ((6 * t + 10) * (6 * t + 9) * (6 * t + 8) * (6 * t + 6)) hsq).trans (le_of_eq (by ring)))
  have hrec : ∀ t : ℕ, hansonH (6 * t + r) ≤ hansonH r * 432 ^ t := by
    intro t
    induction t with
    | zero => simp only [mul_zero, zero_add, pow_zero, mul_one, le_rfl]
    | succ t ih =>
      calc hansonH (6 * (t + 1) + r) = hansonH (6 * t + r + 6) := by congr 1; omega
        _ ≤ 432 * hansonH (6 * t + r) := hstep t
        _ ≤ 432 * (hansonH r * 432 ^ t) := Nat.mul_le_mul_left 432 ih
        _ = hansonH r * 432 ^ (t + 1) := by rw [pow_succ']; ring
  have hbase : hansonH r ^ 6 < 432 ^ r := by interval_cases r <;> decide
  calc hansonH (6 * q + r) ^ 6
      ≤ (hansonH r * 432 ^ q) ^ 6 := Nat.pow_le_pow_left (hrec q) 6
    _ = hansonH r ^ 6 * 432 ^ (6 * q) := by rw [mul_pow, ← pow_mul, mul_comm q 6]
    _ < 432 ^ r * 432 ^ (6 * q) := Nat.mul_lt_mul_of_pos_right hbase (pow_pos (by decide) _)
    _ = 432 ^ (6 * q + r) := by rw [← pow_add, add_comm]

/-- Zero-`Real` three-term Hanson-style (`1 / 2 + 1 / 3 + 1 / 6`) primorial bounds: for every
`n ≥ 1`, `primorial n ^ 5 < 432 ^ n` (`432 ^ (1 / 5) ≈ 3.366 < 4`) and strictly
`primorial n < 4 ^ n` (strengthening Mathlib's `primorial_le_four_pow`). This 3-term truncation is
strictly weaker than D. Hanson's (1972) bound `primorial n < 3 ^ n`, which is not proved here. -/
theorem primorial_pow_five_lt_and_lt_four_pow {n : ℕ} (hn : 1 ≤ n) :
    primorial n ^ 5 < 432 ^ n ∧ primorial n < 4 ^ n := by
  have hfive : ∀ m : ℕ, 1 ≤ m → primorial m ^ 5 < 432 ^ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      by_cases hm5 : m ≤ 5
      · interval_cases m <;> decide
      · set q := m / 6
        set r := m % 6
        have hih_q := ih q (by omega) (by omega)
        have hmq : m = 6 * q + r := (Nat.div_add_mod m 6).symm
        by_cases hr0 : r = 0
        · have hm_eq : m = 6 * q := by omega
          have hH_le : hansonH (6 * q) ≤ 432 ^ q :=
            le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 6 * q + 1)) (hansonH_six_mul_bound q)
          have hP : primorial (6 * q) ≤ primorial q * hansonH (6 * q) := by
            simpa only [show (6 * q) / 6 = q by omega] using primorial_le_mul_hansonH (6 * q)
          rw [hm_eq]
          calc primorial (6 * q) ^ 5
              ≤ (primorial q * hansonH (6 * q)) ^ 5 := Nat.pow_le_pow_left hP 5
            _ = primorial q ^ 5 * hansonH (6 * q) ^ 5 := mul_pow _ _ 5
            _ < 432 ^ q * (432 ^ q) ^ 5 :=
                lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hih_q (pow_pos (hansonH_pos _) 5))
                  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hH_le 5))
            _ = 432 ^ (6 * q) := by rw [← pow_mul, ← pow_add]; congr 1; omega
        · by_cases hr5 : r = 5
          · have hm_eq : m = 6 * q + 5 := by omega
            have hih_q1 := ih (q + 1) (by omega) (by omega)
            have hcomp : ¬ (6 * q + 6).Prime := fun hpr => by
              rcases hpr.eq_one_or_self_of_dvd 2 ⟨3 * q + 3, by omega⟩ with h | h <;> omega
            have hP_eq : primorial (6 * q + 5) = primorial (6 * q + 6) := by
              symm; unfold primorial
              rw [show 6 * q + 6 + 1 = (6 * q + 6) + 1 from rfl, Finset.range_add_one,
                Finset.filter_insert, ite_eq_right hcomp]
            have hP : primorial (6 * q + 6) ≤ primorial (q + 1) * hansonH (6 * q + 6) := by
              simpa only [show (6 * q + 6) / 6 = q + 1 by omega] using
                primorial_le_mul_hansonH (6 * q + 6)
            have hH5 : 432 * hansonH (6 * q + 6) ^ 5 < (432 ^ (q + 1)) ^ 5 := by
              have h13 : 432 < (6 * (q + 1) + 1) ^ 5 :=
                lt_of_lt_of_le (by decide : 432 < 13 ^ 5) (Nat.pow_le_pow_left (by omega) 5)
              calc 432 * hansonH (6 * q + 6) ^ 5
                  < (6 * (q + 1) + 1) ^ 5 * hansonH (6 * q + 6) ^ 5 :=
                    Nat.mul_lt_mul_of_pos_right h13 (pow_pos (hansonH_pos _) 5)
                _ = ((6 * (q + 1) + 1) * hansonH (6 * (q + 1))) ^ 5 := by
                    rw [← mul_pow, show 6 * (q + 1) = 6 * q + 6 by omega]
                _ ≤ (432 ^ (q + 1)) ^ 5 := Nat.pow_le_pow_left (hansonH_six_mul_bound (q + 1)) 5
            rw [hm_eq, hP_eq]
            refine Nat.lt_of_mul_lt_mul_left (a := 432) ?_
            calc 432 * primorial (6 * q + 6) ^ 5
                ≤ 432 * (primorial (q + 1) * hansonH (6 * q + 6)) ^ 5 :=
                  Nat.mul_le_mul_left 432 (Nat.pow_le_pow_left hP 5)
              _ = primorial (q + 1) ^ 5 * (432 * hansonH (6 * q + 6) ^ 5) := by rw [mul_pow]; ring
              _ < 432 ^ (q + 1) * (432 ^ (q + 1)) ^ 5 :=
                  lt_trans (Nat.mul_lt_mul_of_pos_left hH5 (pow_pos (primorial_pos _) 5))
                    (Nat.mul_lt_mul_of_pos_right hih_q1 (pow_pos (pow_pos (by decide) _) 5))
              _ = 432 * 432 ^ (6 * q + 5) := by
                  rw [← pow_mul, ← pow_add, ← pow_succ']; congr 1; omega
          · have hH6 := hansonH_rem_pow_six_lt (q := q) (by omega : 1 ≤ r) (by omega : r ≤ 4)
            have hP : primorial m ≤ primorial q * hansonH m := primorial_le_mul_hansonH m
            have h30 : (primorial m ^ 5) ^ 6 < (432 ^ m) ^ 6 := by
              calc (primorial m ^ 5) ^ 6 = primorial m ^ 30 := by rw [← pow_mul]
                _ ≤ (primorial q * hansonH m) ^ 30 := Nat.pow_le_pow_left hP 30
                _ = (primorial q ^ 5) ^ 6 * (hansonH m ^ 6) ^ 5 := by
                    rw [mul_pow, ← pow_mul, ← pow_mul]
                _ < (432 ^ q) ^ 6 * (432 ^ m) ^ 5 :=
                    lt_trans
                      (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (hmq ▸ hH6) (by decide))
                        (pow_pos (pow_pos (primorial_pos q) 5) 6))
                      (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hih_q (by decide))
                        (pow_pos (pow_pos (by decide) m) 5))
                _ = 432 ^ (6 * q + 5 * m) := by
                    rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
                _ < 432 ^ (6 * m) := Nat.pow_lt_pow_right (by decide) (by omega)
                _ = (432 ^ m) ^ 6 := by rw [← pow_mul, mul_comm]
            by_contra hge
            have := Nat.pow_le_pow_left (show 432 ^ m ≤ primorial m ^ 5 by omega) 6
            omega
  have h5 := hfive n hn
  refine ⟨h5, ?_⟩
  by_contra hge
  have h1 : (4 ^ n) ^ 5 ≤ primorial n ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have h2 : 432 ^ n < (4 ^ 5) ^ n := Nat.pow_lt_pow_left (by decide) (by omega)
  rw [← pow_mul, mul_comm n 5, pow_mul] at h1
  omega

/-! #### Elementary `π(x)` bounds, Ramanujan's two-primes `iff`, and Bertrand–Chebyshev -/

private theorem prime_mod_ne_zero_of_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    p % q ≠ 0 := fun h0 =>
  hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm

private theorem card_primes_le_div_three_add_two (x : ℕ) :
    ((Finset.range (x + 1)).filter Nat.Prime).card ≤ x / 3 + 2 := by
  let S := (Finset.range (x + 1)).filter Nat.Prime
  have hmod6 : ∀ p ∈ S, p = 2 ∨ p = 3 ∨ (p ≠ 1 ∧ (p % 6 = 1 ∨ p % 6 = 5)) := by
    intro p hp
    have hpr := (Finset.mem_filter.mp hp).right
    by_cases h2 : p = 2
    · exact Or.inl h2
    · by_cases h3 : p = 3
      · exact Or.inr (Or.inl h3)
      · right; right
        have hm2 : p % 2 = 1 := by have := hpr.eq_two_or_odd; omega
        have hm3 : p % 3 ≠ 0 := prime_mod_ne_zero_of_ne hpr Nat.prime_three h3
        exact ⟨hpr.ne_one, by omega⟩
  let A1 := (Finset.Icc 1 (x / 6)).image (fun k => 6 * k + 1)
  let A5 := (Finset.range (if x % 6 = 5 then x / 6 + 1 else x / 6)).image (fun k => 6 * k + 5)
  have hsub : S ⊆ ({2, 3} : Finset ℕ) ∪ A1 ∪ A5 := by
    intro p hp
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hp).left
    simp only [A1, A5, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_Icc, Finset.mem_range]
    rcases hmod6 p hp with h2 | h3 | ⟨hne1, hm1 | hm5⟩
    · left; left; left; exact h2
    · left; left; right; exact h3
    · left; right; exact ⟨p / 6, ⟨by omega, by omega⟩, by omega⟩
    · right; refine ⟨p / 6, ?_, by omega⟩
      split_ifs <;> omega
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (({2, 3} : Finset ℕ) ∪ A1) A5
  have h3 := Finset.card_union_le ({2, 3} : Finset ℕ) A1
  have h4 : ({2, 3} : Finset ℕ).card = 2 := by decide
  have hA1 : A1.card ≤ x / 6 :=
    Finset.card_image_le.trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
  have hA5 : A5.card ≤ if x % 6 = 5 then x / 6 + 1 else x / 6 :=
    Finset.card_image_le.trans (by rw [Finset.card_range])
  change S.card ≤ x / 3 + 2
  split_ifs at hA5 <;> omega

private theorem card_primes_le_four_fifteenths_add_four (x : ℕ) :
    ((Finset.range (x + 1)).filter Nat.Prime).card ≤ 4 * x / 15 + 4 := by
  let S := (Finset.range (x + 1)).filter Nat.Prime
  let R : Finset ℕ := {1, 7, 11, 13, 17, 19, 23, 29}
  have h30_mem : ∀ r ∈ Finset.range 30, r % 2 = 1 → r % 3 ≠ 0 → r % 5 ≠ 0 → r ∈ R := by decide
  have hmod30 : ∀ p ∈ S, p = 2 ∨ p = 3 ∨ p = 5 ∨ (p ≠ 1 ∧ p % 30 ∈ R) := by
    intro p hp
    have hpr := (Finset.mem_filter.mp hp).right
    by_cases h2 : p = 2
    · exact Or.inl h2
    · by_cases h3 : p = 3
      · exact Or.inr (Or.inl h3)
      · by_cases h5 : p = 5
        · exact Or.inr (Or.inr (Or.inl h5))
        · right; right; right
          have hm2 : p % 2 = 1 := by have := hpr.eq_two_or_odd; omega
          have hm3 : p % 3 ≠ 0 := prime_mod_ne_zero_of_ne hpr Nat.prime_three h3
          have hm5 : p % 5 ≠ 0 := prime_mod_ne_zero_of_ne hpr (by decide) h5
          refine ⟨hpr.ne_one, h30_mem (p % 30) (Finset.mem_range.mpr (Nat.mod_lt p (by decide))) ?_
            ?_ ?_⟩
          · rw [Nat.mod_mod_of_dvd p (by decide)]; exact hm2
          · rw [Nat.mod_mod_of_dvd p (by decide)]; exact hm3
          · rw [Nat.mod_mod_of_dvd p (by decide)]; exact hm5
  let B := (Finset.range (x / 30)).biUnion (fun k => R.image (fun r => 30 * k + r))
  have hB_card : B.card ≤ 8 * (x / 30) := by
    refine Finset.card_biUnion_le.trans ?_
    have hR : R.card = 8 := by decide
    calc ∑ k ∈ Finset.range (x / 30), (R.image (fun r => 30 * k + r)).card
        ≤ ∑ _k ∈ Finset.range (x / 30), 8 :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans_eq hR
      _ = 8 * (x / 30) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  have h3card : ({2, 3, 5} : Finset ℕ).card = 3 := by decide
  have h4x_div : 4 * x / 15 = 8 * (x / 30) + 4 * (x % 30) / 15 := by
    have hdm : 4 * x = 4 * (x % 30) + 15 * (8 * (x / 30)) := by omega
    rw [hdm, Nat.add_mul_div_left _ _ (by decide), add_comm]
  change S.card ≤ 4 * x / 15 + 4
  let R' : Finset ℕ := insert 1 (R.filter (fun r => r ≤ x % 30))
  let T : Finset ℕ := ({2, 3, 5} : Finset ℕ) ∪ B ∪ R'.image (fun r => 30 * (x / 30) + r)
  have hsub : S ⊆ T \ {1} := by
    intro p hp
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hp).left
    have hpr := (Finset.mem_filter.mp hp).right
    refine Finset.mem_sdiff.mpr ⟨?_, by rw [Finset.mem_singleton]; exact hpr.ne_one⟩
    simp only [T, B, R', Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_filter]
    rcases hmod30 p hp with h2 | h3 | h5 | ⟨_, hRmem⟩
    · left; left; left; exact h2
    · left; left; right; left; exact h3
    · left; left; right; right; exact h5
    · by_cases hdiv : p / 30 < x / 30
      · left; right; exact ⟨p / 30, hdiv, p % 30, hRmem, by omega⟩
      · right; exact ⟨p % 30, Or.inr ⟨hRmem, by omega⟩, by omega⟩
  have h1T : (1 : ℕ) ∈ T := by
    simp only [T, B, R', Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
      Finset.mem_insert]
    by_cases hq0 : x / 30 = 0
    · right; exact ⟨1, Or.inl rfl, by omega⟩
    · left; right; exact ⟨0, by omega, 1, by decide, rfl⟩
  have h1 := (Finset.card_le_card hsub).trans_eq
    (Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr h1T))
  rw [Finset.card_singleton] at h1
  dsimp only [T] at h1
  have h2 := Finset.card_union_le (({2, 3, 5} : Finset ℕ) ∪ B)
    (R'.image (fun r => 30 * (x / 30) + r))
  have h3 := Finset.card_union_le ({2, 3, 5} : Finset ℕ) B
  have h4 : (R'.image (fun r => 30 * (x / 30) + r)).card ≤ R'.card := Finset.card_image_le
  have hrem : ∀ m ∈ Finset.range 30,
      (insert 1 (R.filter (fun r => r ≤ m))).card ≤ 4 * m / 15 + 2 := by decide
  have hR' : R'.card ≤ 4 * (x % 30) / 15 + 2 :=
    hrem (x % 30) (Finset.mem_range.mpr (Nat.mod_lt x (by decide)))
  omega

private theorem four_pow_le_four_mul_centralBinom_sq {n : ℕ} (hn : 1 ≤ n) :
    4 ^ (2 * n) ≤ 4 * n * (n.centralBinom) ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : (k + 1) * (k + 1).centralBinom = 2 * (2 * k + 1) * k.centralBinom :=
      Nat.succ_mul_centralBinom_succ k
    have hsq : (k + 1) ^ 2 * (k + 1).centralBinom ^ 2 =
        4 * (2 * k + 1) ^ 2 * k.centralBinom ^ 2 := by
      calc (k + 1) ^ 2 * (k + 1).centralBinom ^ 2
          = ((k + 1) * (k + 1).centralBinom) ^ 2 := (mul_pow _ _ 2).symm
        _ = (2 * (2 * k + 1) * k.centralBinom) ^ 2 := by rw [hstep]
        _ = 4 * (2 * k + 1) ^ 2 * k.centralBinom ^ 2 := by ring
    have hge : 4 * k * (k + 1) ≤ (2 * k + 1) ^ 2 :=
      le_trans (Nat.le_add_right _ 1) (le_of_eq (by ring))
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos k)
    calc (k + 1) * 4 ^ (2 * (k + 1))
        = 16 * (k + 1) * 4 ^ (2 * k) := by rw [Nat.mul_add, pow_add]; ring
      _ ≤ 16 * (k + 1) * (4 * k * k.centralBinom ^ 2) := Nat.mul_le_mul_left _ ih
      _ = 16 * (4 * k * (k + 1)) * k.centralBinom ^ 2 := by ring
      _ ≤ 16 * (2 * k + 1) ^ 2 * k.centralBinom ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hge)
      _ = 4 * (4 * (2 * k + 1) ^ 2 * k.centralBinom ^ 2) := by ring
      _ = 4 * ((k + 1) ^ 2 * (k + 1).centralBinom ^ 2) := by rw [← hsq]
      _ = (k + 1) * (4 * (k + 1) * (k + 1).centralBinom ^ 2) := by ring

private theorem centralBinom_le_of_card_primes_Ioc {n : ℕ} (hn : 3 ≤ n) :
    n.centralBinom ≤
      (2 * n) ^ (((Finset.range (Nat.sqrt (2 * n) + 1)).filter Nat.Prime).card +
        ((Finset.Ioc n (2 * n)).filter Nat.Prime).card) * 4 ^ (2 * n / 3) := by
  rw [← Nat.prod_pow_factorization_centralBinom n]
  let f : ℕ → ℕ := fun p => p ^ n.centralBinom.factorization p
  let A := (Finset.range (2 * n + 1)).filter Nat.Prime
  have hA : ∏ p ∈ A, f p = ∏ p ∈ Finset.range (2 * n + 1), f p :=
    Finset.prod_filter_of_ne fun p _ h => by_contra fun hp =>
      h (by simp only [f, Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero])
  rw [← hA]
  let P1 := A.filter (fun p => p ≤ Nat.sqrt (2 * n))
  let P2 := A.filter (fun p => Nat.sqrt (2 * n) < p ∧ p ≤ 2 * n / 3)
  let P3 := A.filter (fun p => 2 * n / 3 < p ∧ p ≤ n)
  let P4 := A.filter (fun p => n < p)
  have hsq_lt : Nat.sqrt (2 * n) < 2 * n / 3 + 1 :=
    Nat.sqrt_lt.mpr (by
      have := Nat.mul_le_mul_right (2 * n / 3 + 1) (show 3 ≤ 2 * n / 3 + 1 by omega)
      omega)
  have hA_split : ∏ p ∈ A, f p =
      (∏ p ∈ P1, f p) * (∏ p ∈ P2, f p) * (∏ p ∈ P3, f p) * (∏ p ∈ P4, f p) := by
    have h1 := Finset.prod_filter_mul_prod_filter_not A (fun p => p ≤ Nat.sqrt (2 * n)) f
    have h2 := Finset.prod_filter_mul_prod_filter_not (A.filter (fun p => ¬ p ≤ Nat.sqrt (2 * n)))
      (fun p => p ≤ 2 * n / 3) f
    have h3 := Finset.prod_filter_mul_prod_filter_not
      ((A.filter (fun p => ¬ p ≤ Nat.sqrt (2 * n))).filter (fun p => ¬ p ≤ 2 * n / 3))
      (fun p => p ≤ n) f
    have hP2 : (A.filter (fun p => ¬ p ≤ Nat.sqrt (2 * n))).filter (fun p => p ≤ 2 * n / 3) =
        P2 := by
      ext p; simp only [P2, Finset.mem_filter, and_assoc]; exact and_congr_right fun _ => by omega
    have hP3 : ((A.filter (fun p => ¬ p ≤ Nat.sqrt (2 * n))).filter
        (fun p => ¬ p ≤ 2 * n / 3)).filter (fun p => p ≤ n) = P3 := by
      ext p; simp only [P3, Finset.mem_filter, and_assoc]; exact and_congr_right fun _ => by omega
    have hP4 : ((A.filter (fun p => ¬ p ≤ Nat.sqrt (2 * n))).filter
        (fun p => ¬ p ≤ 2 * n / 3)).filter (fun p => ¬ p ≤ n) = P4 := by
      ext p; simp only [P4, Finset.mem_filter, and_assoc]; exact and_congr_right fun _ => by omega
    rw [hP2] at h2; rw [hP3, hP4] at h3; rw [← h1, ← h2, ← h3]; ring
  have hP1_le : ∏ p ∈ P1, f p ≤
      (2 * n) ^ ((Finset.range (Nat.sqrt (2 * n) + 1)).filter Nat.Prime).card := by
    have hsub : P1 ⊆ (Finset.range (Nat.sqrt (2 * n) + 1)).filter Nat.Prime := fun p hp => by
      have hp1 := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), (Finset.mem_filter.mp hp1.left).right⟩
    calc ∏ p ∈ P1, f p
        ≤ ∏ _p ∈ P1, (2 * n) := Finset.prod_le_prod fun p _ =>
          Nat.pow_factorization_choose_le (by omega)
      _ = (2 * n) ^ P1.card := Finset.prod_const (2 * n)
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (Finset.card_le_card hsub)
  have hP2_le : ∏ p ∈ P2, f p ≤ 4 ^ (2 * n / 3) := by
    have hsub : P2 ⊆ (Finset.range (2 * n / 3 + 1)).filter Nat.Prime := fun p hp => by
      have hp1 := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), (Finset.mem_filter.mp hp1.left).right⟩
    calc ∏ p ∈ P2, f p
        ≤ ∏ p ∈ P2, p := Finset.prod_le_prod fun p hp => by
          have hp1 := Finset.mem_filter.mp hp
          have hpA := Finset.mem_filter.mp hp1.left
          exact (Nat.pow_le_pow_right hpA.right.pos
            (Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp hp1.right.left))).trans_eq (pow_one p)
      _ ≤ primorial (2 * n / 3) :=
          Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ =>
            (Finset.mem_filter.mp hp).right.one_le
      _ ≤ 4 ^ (2 * n / 3) := primorial_le_four_pow (2 * n / 3)
  have hP3_eq : ∏ p ∈ P3, f p = 1 := Finset.prod_eq_one fun p hp => by
    have hp1 := Finset.mem_filter.mp hp
    rw [show f p = p ^ n.centralBinom.factorization p from rfl,
      Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega) hp1.right.right
        (by omega), pow_zero]
  have hP4_le : ∏ p ∈ P4, f p ≤ (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
    have hsub : P4 ⊆ (Finset.Ioc n (2 * n)).filter Nat.Prime := fun p hp => by
      have hp1 := Finset.mem_filter.mp hp
      have hpA := Finset.mem_filter.mp hp1.left
      have hlt := Finset.mem_range.mp hpA.left
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp1.right, by omega⟩, hpA.right⟩
    calc ∏ p ∈ P4, f p
        ≤ ∏ _p ∈ P4, (2 * n) := Finset.prod_le_prod fun p _ =>
          Nat.pow_factorization_choose_le (by omega)
      _ = (2 * n) ^ P4.card := Finset.prod_const (2 * n)
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (Finset.card_le_card hsub)
  rw [hA_split, hP3_eq, mul_one]
  calc (∏ p ∈ P1, f p) * (∏ p ∈ P2, f p) * (∏ p ∈ P4, f p)
      = ((∏ p ∈ P1, f p) * (∏ p ∈ P4, f p)) * (∏ p ∈ P2, f p) := by ring
    _ ≤ ((2 * n) ^ ((Finset.range (Nat.sqrt (2 * n) + 1)).filter Nat.Prime).card *
          (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card) * 4 ^ (2 * n / 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul hP1_le hP4_le) hP2_le
    _ = _ := by rw [← pow_add]

private theorem mul_succ_cube_le_mul_two_pow {a b m₀ m : ℕ} (hm₀ : 3 ≤ m₀) (hm : m₀ ≤ m)
    (hbase : a * (m₀ + 1) ^ 3 ≤ b * 2 ^ m₀) : a * (m + 1) ^ 3 ≤ b * 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => exact hbase
  | succ k hk ih =>
    have hratio : (k + 2) ^ 3 ≤ 2 * (k + 1) ^ 3 := by
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (hm₀.trans hk)
      exact le_trans (Nat.le_add_right _ (u ^ 3 + 9 * u ^ 2 + 21 * u + 3)) (le_of_eq (by ring))
    calc a * (k + 2) ^ 3 ≤ a * (2 * (k + 1) ^ 3) := Nat.mul_le_mul_left a hratio
      _ = 2 * (a * (k + 1) ^ 3) := by ring
      _ ≤ 2 * (b * 2 ^ k) := Nat.mul_le_mul_left 2 ih
      _ = b * 2 ^ (k + 1) := by rw [pow_succ']; ring

private theorem ramanujan_asymp_contradiction {s : ℕ} (hs : 17 ≤ s) :
    2 * (s + 1) ^ 2 * (s + 1) ^ (4 * (s / 3 + 3)) ≤ 4 ^ (2 * (s ^ 2 / 6)) := by
  have h3 : (s + 1) ^ 3 ≤ 2 ^ (s - 3) := by
    have h8 := mul_succ_cube_le_mul_two_pow (a := 8) (b := 1) (m₀ := 17) (by decide) hs (by decide)
    rw [one_mul, show 2 ^ s = 8 * 2 ^ (s - 3) by
      rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_add, Nat.add_sub_of_le (by omega)]] at h8
    exact Nat.le_of_mul_le_mul_left h8 (by decide)
  have hexp : 3 + (4 * (s / 3 + 3) + 2) * (s - 3) ≤ 12 * (s ^ 2 / 6) := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hs
    have hsq : (17 + u) ^ 2 ≤ 6 * ((17 + u) ^ 2 / 6) + 5 := by omega
    have h3s : 3 * (4 * ((17 + u) / 3 + 3) + 2) ≤ 4 * (17 + u) + 42 := by omega
    have hmul : 3 * ((4 * ((17 + u) / 3 + 3) + 2) * (14 + u)) ≤
        (4 * (17 + u) + 42) * (14 + u) := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right (14 + u) h3s
    have hpoly : 9 + (4 * (17 + u) + 42) * (14 + u) + 30 ≤ 6 * (17 + u) ^ 2 :=
      le_trans (Nat.le_add_right _ (2 * u ^ 2 + 38 * u + 155)) (le_of_eq (by ring))
    rw [show 17 + u - 3 = 14 + u by omega]
    omega
  have hpow3 :
      (2 * (s + 1) ^ 2 * (s + 1) ^ (4 * (s / 3 + 3))) ^ 3 ≤ (4 ^ (2 * (s ^ 2 / 6))) ^ 3 := by
    calc (2 * (s + 1) ^ 2 * (s + 1) ^ (4 * (s / 3 + 3))) ^ 3
        = 2 ^ 3 * ((s + 1) ^ 3) ^ (4 * (s / 3 + 3) + 2) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add, ← pow_mul]
          congr 2; ring
      _ ≤ 2 ^ 3 * (2 ^ (s - 3)) ^ (4 * (s / 3 + 3) + 2) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 _)
      _ = 2 ^ (3 + (4 * (s / 3 + 3) + 2) * (s - 3)) := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ (12 * (s ^ 2 / 6)) := Nat.pow_le_pow_right (by decide) hexp
      _ = (4 ^ (2 * (s ^ 2 / 6))) ^ 3 := by
          rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, ← pow_mul]; congr 1; ring
  by_contra hgt
  have := Nat.pow_lt_pow_left (show 4 ^ (2 * (s ^ 2 / 6)) <
      2 * (s + 1) ^ 2 * (s + 1) ^ (4 * (s / 3 + 3)) by omega) (by decide : 3 ≠ 0)
  omega

private theorem exists_mem_of_ladder {α : Type*} (val : α → ℕ) (step : ℕ → α → Bool)
    (hi : ℕ) {n : ℕ} (hhi : n < hi) :
    ∀ (lo : ℕ) (l : List α), lo ≤ n →
      l.foldr (fun x acc => fun a => step a x && acc (val x)) (fun a => decide (hi ≤ a)) lo = true →
      ∃ lo' x, lo' ≤ n ∧ x ∈ l ∧ n < val x ∧ step lo' x = true := by
  intro lo l
  induction l generalizing lo with
  | nil =>
    intro hlo hge
    exact absurd (lt_of_lt_of_le hhi (of_decide_eq_true hge)) (not_lt.mpr hlo)
  | cons x t ih =>
    intro hlo h
    rw [List.foldr_cons, Bool.and_eq_true] at h
    by_cases hlt : n < val x
    · exact ⟨lo, x, hlo, List.mem_cons_self, hlt, h.left⟩
    · obtain ⟨lo', y, hlo', hy, hy1, hy2⟩ := ih (val x) (by omega) h.right
      exact ⟨lo', y, hlo', List.mem_cons_of_mem x hy, hy1, hy2⟩

/-- S. Ramanujan's (1919) strengthened Bertrand theorem in exact `iff` form: the interval `(n, 2 n]`
contains at least two distinct primes iff `n = 4` or `6 ≤ n`. -/
theorem ramanujan_two_primes_Ioc_iff (n : ℕ) :
    (∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ n < p₁ ∧ p₁ < p₂ ∧ p₂ ≤ 2 * n) ↔
      n = 4 ∨ 6 ≤ n := by
  constructor
  · rintro ⟨p₁, p₂, hp₁, hp₂, h1, h2, h3⟩
    by_contra hnot
    have hcard : 2 ≤ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
      have hsub : ({p₁, p₂} : Finset ℕ) ⊆ (Finset.Ioc n (2 * n)).filter Nat.Prime := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_Ioc.mpr ⟨h1, le_of_lt (lt_of_lt_of_le h2 h3)⟩, hp₁⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_trans h1 h2, h3⟩, hp₂⟩
      exact (Finset.card_pair (ne_of_lt h2)).symm.trans_le (Finset.card_le_card hsub)
    have hsmall : ∀ m ∈ ({0, 1, 2, 3, 5} : Finset ℕ),
        ((Finset.Ioc m (2 * m)).filter Nat.Prime).card ≤ 1 := by decide
    have hmem : n ∈ ({0, 1, 2, 3, 5} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have := hsmall n hmem
    omega
  · intro hn
    by_cases h4 : n = 4
    · subst h4; exact ⟨5, 7, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · by_cases h144 : n ≤ 144
      · let pairs : List (ℕ × ℕ) :=
          [(7, 11), (11, 13), (13, 19), (19, 23), (23, 37), (37, 43), (43, 73), (73, 83),
           (83, 139), (139, 163), (163, 193)]
        have hch : pairs.foldr (fun (ab : ℕ × ℕ) acc => fun a => decide (ab.2 ≤ 2 * a) && acc ab.1)
            (fun a => decide (145 ≤ a)) 6 = true := rfl
        have hpr : ∀ ab ∈ pairs, ab.1.Prime ∧ ab.2.Prime ∧ ab.1 < ab.2 := by
          repeat (first | exact List.forall_mem_nil _ |
            refine List.forall_mem_cons.mpr ⟨by norm_num, ?_⟩)
        obtain ⟨lo, ab, hlo, hab, h1, h2⟩ := exists_mem_of_ladder Prod.fst
          (fun a (ab : ℕ × ℕ) => decide (ab.2 ≤ 2 * a)) 145 (n := n) (by omega) 6 pairs
          (by omega) hch
        obtain ⟨hp1, hp2, hlt⟩ := hpr ab hab
        have h2' : ab.2 ≤ 2 * lo := of_decide_eq_true h2
        exact ⟨ab.1, ab.2, hp1, hp2, h1, hlt, by omega⟩
      · have hn145 : 145 ≤ n := by omega
        by_contra hno
        have hcard_le : ((Finset.Ioc n (2 * n)).filter Nat.Prime).card ≤ 1 := by
          by_contra hgt
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp
            (show 1 < ((Finset.Ioc n (2 * n)).filter Nat.Prime).card by omega)
          have ha' := Finset.mem_filter.mp ha
          have hb' := Finset.mem_filter.mp hb
          have haI := Finset.mem_Ioc.mp ha'.left
          have hbI := Finset.mem_Ioc.mp hb'.left
          rcases lt_or_gt_of_ne hab with hlt | hgt'
          · exact hno ⟨a, b, ha'.right, hb'.right, haI.left, hlt, hbI.right⟩
          · exact hno ⟨b, a, hb'.right, ha'.right, hbI.left, hgt', haI.right⟩
        set s := Nat.sqrt (2 * n)
        have hs17 : 17 ≤ s := Nat.le_sqrt.mpr (by omega)
        have h2n_lt : 2 * n < (s + 1) ^ 2 := by simpa only [sq] using Nat.lt_succ_sqrt (2 * n)
        have hpi := card_primes_le_div_three_add_two (Nat.sqrt (2 * n))
        have hcb_ub' : n.centralBinom ≤ (2 * n) ^ (s / 3 + 3) * 4 ^ (2 * n / 3) :=
          (centralBinom_le_of_card_primes_Ioc (by omega : 3 ≤ n)).trans
            (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by dsimp only [s]; omega)))
        have hcomb : 4 ^ (2 * n) ≤ 4 * n * ((2 * n) ^ (s / 3 + 3) * 4 ^ (2 * n / 3)) ^ 2 :=
          (four_pow_le_four_mul_centralBinom_sq (by omega : 1 ≤ n)).trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcb_ub' 2))
        have hcancel : 4 ^ (2 * (n - 2 * n / 3)) ≤ 4 * n * (2 * n) ^ (2 * (s / 3 + 3)) := by
          refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (by decide : 0 < 4) (2 * (2 * n / 3)))
          calc 4 ^ (2 * (n - 2 * n / 3)) * 4 ^ (2 * (2 * n / 3))
              = 4 ^ (2 * n) := by rw [← pow_add]; congr 1; omega
            _ ≤ 4 * n * ((2 * n) ^ (s / 3 + 3) * 4 ^ (2 * n / 3)) ^ 2 := hcomb
            _ = 4 * n * (2 * n) ^ (2 * (s / 3 + 3)) * 4 ^ (2 * (2 * n / 3)) := by
                rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (s / 3 + 3) 2, mul_comm (2 * n / 3) 2]
                ring
        have hns : s ^ 2 / 6 ≤ n - 2 * n / 3 := by
          have hs2 : s ^ 2 ≤ 2 * n := by simpa only [sq] using Nat.sqrt_le (2 * n)
          have hdiv6 : s ^ 2 / 6 ≤ 2 * n / 6 := Nat.div_le_div_right hs2
          omega
        have hlhs : 4 ^ (2 * (s ^ 2 / 6)) ≤ 4 ^ (2 * (n - 2 * n / 3)) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have hrhs : 4 * n * (2 * n) ^ (2 * (s / 3 + 3)) <
            2 * (s + 1) ^ 2 * (s + 1) ^ (4 * (s / 3 + 3)) := by
          have h2 : (2 * n) ^ (2 * (s / 3 + 3)) ≤ (s + 1) ^ (4 * (s / 3 + 3)) := by
            calc (2 * n) ^ (2 * (s / 3 + 3))
                ≤ ((s + 1) ^ 2) ^ (2 * (s / 3 + 3)) := Nat.pow_le_pow_left (by omega) _
              _ = (s + 1) ^ (4 * (s / 3 + 3)) := by rw [← pow_mul]; congr 1; ring
          exact lt_of_lt_of_le
            (Nat.mul_lt_mul_of_pos_right (show 4 * n < 2 * (s + 1) ^ 2 by omega)
              (pow_pos (by omega) _))
            (Nat.mul_le_mul_left _ h2)
        have hasymp := ramanujan_asymp_contradiction hs17
        omega

/-- J. Bertrand (1845) and P. L. Chebyshev's (1852) theorem (strictly zero-`Real`, without
importing `Mathlib.NumberTheory.Bertrand`): for every `n ≥ 1`, there exists a prime `p`
satisfying `n < p ≤ 2 * n`. -/
theorem bertrand_chebyshev_exists_prime {n : ℕ} (hn : 1 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2 * n := by
  by_cases hn6 : 6 ≤ n
  · obtain ⟨p₁, _, hp₁, _, h1, h2, h3⟩ := (ramanujan_two_primes_Ioc_iff n).mpr (Or.inr hn6)
    exact ⟨p₁, hp₁, h1, le_of_lt (lt_of_lt_of_le h2 h3)⟩
  · interval_cases n
    · exact ⟨2, by norm_num, by omega, by omega⟩
    · exact ⟨3, by norm_num, by omega, by omega⟩
    · exact ⟨5, by norm_num, by omega, by omega⟩
    · exact ⟨5, by norm_num, by omega, by omega⟩
    · exact ⟨7, by norm_num, by omega, by omega⟩

/-! #### Sylvester–Schur theorem (1892/1929) via Erdős's binomial method -/

private theorem choose_bound_A_and_B {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    (hno : ∀ p : ℕ, p.Prime → k < p → ¬ p ∣ m.choose k) :
    m.choose k ≤ m ^ ((Finset.range (k + 1)).filter Nat.Prime).card ∧
      m.choose k ≤ m ^ ((Finset.range (Nat.sqrt m + 1)).filter Nat.Prime).card * primorial k := by
  have hm_pos : 0 < m := by omega
  have hprod := Nat.prod_pow_factorization_choose m k hkm
  rw [← hprod]
  let f : ℕ → ℕ := fun p => p ^ (m.choose k).factorization p
  let A := (Finset.range (k + 1)).filter Nat.Prime
  have hsupp : ∏ p ∈ Finset.range (m + 1), f p = ∏ p ∈ A, f p := by
    have hsub : A ⊆ Finset.range (m + 1) := fun p hp =>
      Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_filter.mp hp).left; omega)
    symm
    refine Finset.prod_subset hsub fun p hp hpA => ?_
    by_cases hpr : p.Prime
    · have hgt : k < p := by
        by_contra hle
        exact hpA (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩)
      simp only [f, Nat.factorization_eq_zero_of_not_dvd (hno p hpr hgt), pow_zero]
    · simp only [f, Nat.factorization_eq_zero_of_not_prime _ hpr, pow_zero]
  rw [hsupp]
  refine ⟨?_, ?_⟩
  · calc ∏ p ∈ A, f p
        ≤ ∏ _p ∈ A, m := Finset.prod_le_prod fun p _ => Nat.pow_factorization_choose_le hm_pos
      _ = m ^ A.card := Finset.prod_const m
  · let A1 := A.filter (fun p => p ≤ Nat.sqrt m)
    let A2 := A.filter (fun p => ¬ p ≤ Nat.sqrt m)
    rw [← Finset.prod_filter_mul_prod_filter_not A (fun p => p ≤ Nat.sqrt m) f]
    refine Nat.mul_le_mul ?_ ?_
    · have hsub : A1 ⊆ (Finset.range (Nat.sqrt m + 1)).filter Nat.Prime := fun p hp => by
        have hp1 := Finset.mem_filter.mp hp
        have hpA := Finset.mem_filter.mp hp1.left
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpA.right⟩
      calc ∏ p ∈ A1, f p
          ≤ ∏ _p ∈ A1, m := Finset.prod_le_prod fun p _ => Nat.pow_factorization_choose_le hm_pos
        _ = m ^ A1.card := Finset.prod_const m
        _ ≤ m ^ ((Finset.range (Nat.sqrt m + 1)).filter Nat.Prime).card :=
            Nat.pow_le_pow_right hm_pos (Finset.card_le_card hsub)
    · calc ∏ p ∈ A2, f p
          ≤ ∏ p ∈ A2, p := Finset.prod_le_prod fun p hp => by
            have hp1 := Finset.mem_filter.mp hp
            have hpA := Finset.mem_filter.mp hp1.left
            have hle1 : (m.choose k).factorization p ≤ 1 :=
              Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (by omega))
            exact (Nat.pow_le_pow_right hpA.right.pos hle1).trans_eq (pow_one p)
        _ ≤ primorial k :=
            Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ A) fun p hp _ =>
              (Finset.mem_filter.mp hp).right.one_le

private theorem choose_div_pow_mono {k r : ℕ} (hr : r ≤ k) :
    ∀ {m₁ m₂ : ℕ}, k ≤ m₁ → m₁ ≤ m₂ →
      m₁.choose k * m₂ ^ r ≤ m₂.choose k * m₁ ^ r := by
  intro m₁ m₂ hk hle
  induction m₂, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have hstep : m.choose k * (m + 1) ^ r ≤ (m + 1).choose k * m ^ r := by
      have hid : (m + 1 - k) * (m + 1).choose k = (m + 1) * m.choose k := by
        have h4 : (m + 1 - k) * (m + 1).choose k * k.factorial =
            (m + 1) * m.choose k * k.factorial := by
          have ha := Nat.descFactorial_eq_factorial_mul_choose (m + 1) k
          have hb := Nat.descFactorial_eq_factorial_mul_choose m k
          have hc : (m + 1 - k) * (m + 1).descFactorial k = (m + 1) * m.descFactorial k := by
            cases k with
            | zero => simp only [Nat.sub_zero, Nat.descFactorial_zero, mul_one]
            | succ k' =>
              rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
                Finset.prod_range_succ', Finset.prod_range_succ]
              have hshift : ∏ j ∈ Finset.range k', (m + 1 - (j + 1)) =
                  ∏ j ∈ Finset.range k', (m - j) :=
                Finset.prod_congr rfl fun j _ => Nat.succ_sub_succ m j
              rw [Nat.sub_zero, Nat.succ_sub_succ, hshift]
              ring
          calc (m + 1 - k) * (m + 1).choose k * k.factorial
              = (m + 1 - k) * (k.factorial * (m + 1).choose k) := by ring
            _ = (m + 1 - k) * (m + 1).descFactorial k := by rw [← ha]
            _ = (m + 1) * m.descFactorial k := hc
            _ = (m + 1) * (k.factorial * m.choose k) := by rw [hb]
            _ = (m + 1) * m.choose k * k.factorial := by ring
        exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k) h4
      have hpow_le : (m + 1 - k) * (m + 1) ^ r ≤ (m + 1) * m ^ r := by
        have hkm : k ≤ m := hk.trans hm
        have h1 : (m + 1 - k) * (m + 1) ^ r ≤ (m + 1 - r) * (m + 1) ^ r :=
          Nat.mul_le_mul_right _ (by omega)
        refine h1.trans ?_
        have hgen : ∀ t : ℕ, t ≤ m → (m + 1 - t) * (m + 1) ^ t ≤ (m + 1) * m ^ t := by
          intro t ht
          induction t with
          | zero => simp only [Nat.sub_zero, pow_zero, mul_one, le_rfl]
          | succ t iht =>
            have hprev := iht (by omega)
            have hstep2 : (m + 1 - (t + 1)) * (m + 1) ≤ (m + 1 - t) * m := by
              have hsub : m + 1 - t = (m + 1 - (t + 1)) + 1 := by omega
              rw [hsub, Nat.mul_succ, Nat.succ_mul]
              omega
            calc (m + 1 - (t + 1)) * (m + 1) ^ (t + 1)
                = ((m + 1 - (t + 1)) * (m + 1)) * (m + 1) ^ t := by rw [pow_succ']; ring
              _ ≤ ((m + 1 - t) * m) * (m + 1) ^ t := Nat.mul_le_mul_right _ hstep2
              _ = m * ((m + 1 - t) * (m + 1) ^ t) := by ring
              _ ≤ m * ((m + 1) * m ^ t) := Nat.mul_le_mul_left m hprev
              _ = (m + 1) * m ^ (t + 1) := by rw [pow_succ']; ring
        exact hgen r (hr.trans hkm)
      have hpos : 0 < m + 1 - k := by omega
      refine Nat.le_of_mul_le_mul_left ?_ hpos
      calc (m + 1 - k) * (m.choose k * (m + 1) ^ r)
          = m.choose k * ((m + 1 - k) * (m + 1) ^ r) := by ring
        _ ≤ m.choose k * ((m + 1) * m ^ r) := Nat.mul_le_mul_left _ hpow_le
        _ = ((m + 1) * m.choose k) * m ^ r := by ring
        _ = ((m + 1 - k) * (m + 1).choose k) * m ^ r := by rw [← hid]
        _ = (m + 1 - k) * ((m + 1).choose k * m ^ r) := by ring
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · have hk0 : k = 0 := by omega
      have hr0 : r = 0 := by omega
      subst hk0 hr0; simp only [Nat.choose_zero_right, pow_zero, mul_one, le_rfl]
    · have hm_pos : 0 < m ^ r := pow_pos hmpos r
      refine Nat.le_of_mul_le_mul_right ?_ hm_pos
      calc m₁.choose k * (m + 1) ^ r * m ^ r
          = (m₁.choose k * m ^ r) * (m + 1) ^ r := by ring
        _ ≤ (m.choose k * m₁ ^ r) * (m + 1) ^ r := Nat.mul_le_mul_right _ ih
        _ = (m.choose k * (m + 1) ^ r) * m₁ ^ r := by ring
        _ ≤ ((m + 1).choose k * m ^ r) * m₁ ^ r := Nat.mul_le_mul_right _ hstep
        _ = (m + 1).choose k * m₁ ^ r * m ^ r := by ring

private theorem choose_gt_pow_of_le {k r m₁ m₂ : ℕ} (hr : r ≤ k) (hk : 1 ≤ k) (hkm : k ≤ m₁)
    (hle : m₁ ≤ m₂) (hgt : m₁ ^ r < m₁.choose k) : m₂ ^ r < m₂.choose k := by
  have hmono := choose_div_pow_mono hr hkm hle
  by_contra hle2
  have h1 : m₂.choose k * m₁ ^ r ≤ m₂ ^ r * m₁ ^ r := Nat.mul_le_mul_right _ (by omega)
  have h2 : m₁ ^ r * m₂ ^ r < m₁.choose k * m₂ ^ r :=
    Nat.mul_lt_mul_of_pos_right hgt (pow_pos (by omega) r)
  rw [mul_comm (m₁ ^ r) (m₂ ^ r)] at h2
  omega

private theorem choose_mul_pow_ge {m k : ℕ} (hkm : k ≤ m) :
    m ^ k ≤ k ^ k * m.choose k := by
  have hdesc : k.factorial * m.choose k = ∏ j ∈ Finset.range k, (m - j) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  have hprod : ∏ j ∈ Finset.range k, (m * (k - j)) ≤ ∏ j ∈ Finset.range k, (k * (m - j)) := by
    refine Finset.prod_le_prod fun j hj => ?_
    have hjlt := Finset.mem_range.mp hj
    have h1 : m * (k - j) + m * j = m * k := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have h2 : k * (m - j) + k * j = k * m := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have h3 : k * j ≤ m * j := Nat.mul_le_mul_right j hkm
    have h4 : m * k = k * m := mul_comm m k
    omega
  have hfact : k.factorial = ∏ j ∈ Finset.range k, (k - j) := by
    rw [← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_range, ← hfact, ← hdesc] at hprod
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.factorial_pos k)
  calc m ^ k * k.factorial
      ≤ k ^ k * (k.factorial * m.choose k) := hprod
    _ = k ^ k * m.choose k * k.factorial := by ring

private theorem choose_ge_pow_of_mul_le {m k t : ℕ} (ht : t * k ≤ m) :
    t ^ k ≤ m.choose k := by
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp only [pow_zero, Nat.choose_zero_right, le_rfl]
    · rw [zero_pow hkpos.ne']; exact Nat.zero_le _
  · rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp only [pow_zero, Nat.choose_zero_right, le_rfl]
    · have hkm : k ≤ m := le_trans (Nat.le_mul_of_pos_left k htpos) ht
      have h1 := choose_mul_pow_ge hkm
      have hpow : (t * k) ^ k ≤ m ^ k := Nat.pow_le_pow_left ht k
      rw [mul_pow] at hpow
      refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hkpos k)
      calc t ^ k * k ^ k ≤ m ^ k := hpow
        _ ≤ k ^ k * m.choose k := h1
        _ = m.choose k * k ^ k := mul_comm _ _

private theorem choose_mul_ge_pow_of_ratio {a C m k₀ : ℕ} (hm : 2 ≤ m)
    (hbase : ∀ k ≤ k₀, a ^ k ≤ C * (m * k).choose k)
    (hratio : a * ∏ j ∈ Finset.Icc 1 (m - 1), ((m - 1) * k₀ + j) ≤
      m * ∏ j ∈ Finset.Icc 1 (m - 1), (m * k₀ + j)) (k : ℕ) :
    a ^ k ≤ C * (m * k).choose k := by
  rcases le_or_gt k k₀ with hk | hlt
  · exact hbase k hk
  · set d := m - 1
    have hmd : m = d + 1 := by omega
    have hfac_add : ∀ x r : ℕ, (x + r).factorial = (∏ j ∈ Finset.Icc 1 r, (x + j)) * x.factorial :=
      fun x r => by
        rw [← choose_add_mul_factorial]; simpa only [Nat.add_sub_cancel] using
          (Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left r x)).symm
    have hch : ∀ s : ℕ, (m * s).choose s * (s.factorial * (d * s).factorial) = (m * s).factorial :=
      fun s => by
        have h := Nat.choose_mul_factorial_mul_factorial
          (Nat.le_mul_of_pos_left s (by omega : 0 < m))
        rwa [show m * s - s = d * s by rw [hmd, Nat.add_mul, one_mul, Nat.add_sub_cancel],
          mul_assoc] at h
    have hge : k₀ ≤ k := le_of_lt hlt; clear hlt
    induction k, hge using Nat.le_induction with
    | base => exact hbase k₀ le_rfl
    | succ t ht ih =>
      have hprod_mono : (∏ j ∈ Finset.Icc 1 d, (m * k₀ + j)) *
          (∏ j ∈ Finset.Icc 1 d, (d * t + j)) ≤
          (∏ j ∈ Finset.Icc 1 d, (d * k₀ + j)) * (∏ j ∈ Finset.Icc 1 d, (m * t + j)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod fun j _ => ?_
        obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
        exact le_trans (Nat.le_add_right _ (j * u)) (le_of_eq (by rw [hmd]; ring))
      have hpoly0 : a * ∏ j ∈ Finset.Icc 1 d, (d * t + j) ≤
          m * ∏ j ∈ Finset.Icc 1 d, (m * t + j) := by
        refine Nat.le_of_mul_le_mul_left ?_
          (Finset.prod_pos fun j hj => by have := (Finset.mem_Icc.mp hj).left; omega :
            0 < ∏ j ∈ Finset.Icc 1 d, (m * k₀ + j))
        calc (∏ j ∈ Finset.Icc 1 d, (m * k₀ + j)) * (a * ∏ j ∈ Finset.Icc 1 d, (d * t + j))
            ≤ (a * ∏ j ∈ Finset.Icc 1 d, (d * k₀ + j)) * ∏ j ∈ Finset.Icc 1 d, (m * t + j) := by
              rw [mul_left_comm]
              exact (Nat.mul_le_mul_left a hprod_mono).trans (le_of_eq (mul_assoc _ _ _).symm)
          _ ≤ (∏ j ∈ Finset.Icc 1 d, (m * k₀ + j)) * (m * ∏ j ∈ Finset.Icc 1 d, (m * t + j)) :=
              (Nat.mul_le_mul_right _ hratio).trans (le_of_eq (by rw [mul_assoc, mul_left_comm]))
      have hpoly : a * ((t + 1) * ∏ j ∈ Finset.Icc 1 d, (d * t + j)) ≤
          ∏ j ∈ Finset.Icc 1 m, (m * t + j) := by
        rw [hmd, Finset.prod_Icc_succ_top (by omega : 1 ≤ d + 1), ← hmd]
        exact (le_of_eq (mul_left_comm _ _ _)).trans
          ((Nat.mul_le_mul_left (t + 1) hpoly0).trans (le_of_eq (by ring)))
      have hstep : a * (m * t).choose t ≤ (m * (t + 1)).choose (t + 1) := by
        refine Nat.le_of_mul_le_mul_right ?_
          (mul_pos (mul_pos (Nat.factorial_pos (t + 1)) (Nat.factorial_pos (d * (t + 1))))
            (mul_pos (Nat.factorial_pos t) (Nat.factorial_pos (d * t))))
        calc a * (m * t).choose t *
              ((t + 1).factorial * (d * (t + 1)).factorial * (t.factorial * (d * t).factorial))
            = a * ((t + 1) * ∏ j ∈ Finset.Icc 1 d, (d * t + j)) *
                ((m * t).factorial * (t.factorial * (d * t).factorial)) := by
                rw [mul_assoc a, mul_left_comm ((m * t).choose t), hch t, Nat.factorial_succ t,
                  Nat.mul_succ d t, hfac_add]; ring
          _ ≤ (∏ j ∈ Finset.Icc 1 m, (m * t + j)) *
                ((m * t).factorial * (t.factorial * (d * t).factorial)) :=
                Nat.mul_le_mul_right _ hpoly
          _ = _ := by rw [← mul_assoc, ← hfac_add (m * t) m, ← Nat.mul_succ, ← hch (t + 1)]; ring
      calc a ^ (t + 1) = a * a ^ t := pow_succ' a t
        _ ≤ C * (a * (m * t).choose t) :=
            (Nat.mul_le_mul_left a ih).trans (le_of_eq (mul_left_comm _ _ _))
        _ ≤ C * (m * (t + 1)).choose (t + 1) := Nat.mul_le_mul_left C hstep

private theorem ten_mul_choose_eight_ge (k : ℕ) : 18 ^ k ≤ 10 * (8 * k).choose k :=
  choose_mul_ge_pow_of_ratio (m := 8) (k₀ := 4) (by decide)
    (fun j hj => by interval_cases j <;> decide) (by decide) k

private theorem six_pow_four_mul_choose_three_ge (k : ℕ) :
    6 ^ k ≤ 6 ^ 4 * (3 * k).choose k :=
  choose_mul_ge_pow_of_ratio (m := 3) (k₀ := 4) (by decide)
    (fun j hj => by interval_cases j <;> decide) (by decide) k

private theorem lin_le_two_pow_sub_two {a b m : ℕ} (hm : 8 ≤ m) (hbase : a * 8 + b ≤ 64)
    (ha : a ≤ 64) : a * m + b ≤ 2 ^ (m - 2) := by
  induction m, hm using Nat.le_induction with
  | base => exact hbase.trans (by norm_num)
  | succ r hr ihr =>
    have h1 : r + 1 - 2 = (r - 2) + 1 := by omega
    rw [h1, pow_succ']
    have hmul : a * (r + 1) + b = a * r + b + a := by ring
    have h64 : 64 ≤ 2 ^ (r - 2) := (by norm_num : 64 ≤ 2 ^ 6).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    omega

private theorem nat_step3_induction {P : ℕ → Prop} {b : ℕ}
    (hbase : ∀ w : ℕ, b ≤ w → w ≤ b + 2 → P w)
    (hstep : ∀ w : ℕ, b ≤ w → P w → P (w + 3)) {u : ℕ} (hu : b ≤ u) : P u := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    by_cases hle : u ≤ b + 2
    · exact hbase u hu hle
    · have hw : b ≤ u - 3 := by omega
      have hres := hstep (u - 3) hw (ih (u - 3) (by omega) hw)
      rwa [show u - 3 + 3 = u by omega] at hres

private theorem sqrt_mul_bounds {a k m b : ℕ} (ha : 0 < a) (hb : b ^ 2 ≤ a * k)
    (hm : m < a * k) :
    let u := Nat.sqrt (a * k)
    b ≤ u ∧ u ^ 2 / a ≤ k ∧ m < (u + 1) ^ 2 ∧ Nat.sqrt m ≤ u := by
  dsimp only
  set u := Nat.sqrt (a * k)
  have h1 : u ^ 2 ≤ a * k := by simpa only [sq] using Nat.sqrt_le (a * k)
  have h2 : a * k < (u + 1) ^ 2 := by simpa only [sq] using Nat.lt_succ_sqrt (a * k)
  refine ⟨Nat.le_sqrt.mpr (by simpa only [sq] using hb), (Nat.div_le_iff_le_mul_add_pred ha).mpr ?_,
    by omega, Nat.sqrt_le_sqrt (by omega)⟩
  omega

private theorem ss_r3_asymp {u : ℕ} (hu : 45 ≤ u) :
    6 ^ 20 * (u + 1) ^ (10 * (u / 3 + 2)) < 18 ^ (u ^ 2 / 8) := by
  have hbase : ∀ w : ℕ, 45 ≤ w → w ≤ 47 →
      6 ^ 20 * (w + 1) ^ (10 * (w / 3 + 2)) < 18 ^ (w ^ 2 / 8) := by
    intro w h1 h2
    have h48 : 48 ^ 5 < 18 ^ 7 := by norm_num
    have h6_20 : 6 ^ 20 < 18 ^ 13 := by norm_num
    have hw_exp : 10 * (w / 3 + 2) = 170 := by omega
    have hw_sq : 251 ≤ w ^ 2 / 8 := by
      have : 45 ^ 2 ≤ w ^ 2 := Nat.pow_le_pow_left h1 2
      omega
    rw [hw_exp]
    calc 6 ^ 20 * (w + 1) ^ 170
        ≤ 6 ^ 20 * 48 ^ 170 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 170)
      _ = 6 ^ 20 * (48 ^ 5) ^ 34 := by rw [← pow_mul]
      _ < 18 ^ 13 * (18 ^ 7) ^ 34 :=
          lt_trans
            (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h48 (by decide))
              (pow_pos (by decide) _))
            (Nat.mul_lt_mul_of_pos_right h6_20 (pow_pos (pow_pos (by decide) 7) 34))
      _ = 18 ^ 251 := by rw [← pow_mul, ← pow_add]
      _ ≤ 18 ^ (w ^ 2 / 8) := Nat.pow_le_pow_right (by decide) hw_sq
  have hstep : ∀ w : ℕ, 45 ≤ w →
      6 ^ 20 * (w + 1) ^ (10 * (w / 3 + 2)) < 18 ^ (w ^ 2 / 8) →
      6 ^ 20 * (w + 4) ^ (10 * ((w + 3) / 3 + 2)) < 18 ^ ((w + 3) ^ 2 / 8) := by
    intro w hw ih
    have hrat : (w + 4) ^ (10 * (w / 3 + 2)) ≤
        2 ^ (w / 3 + 2) * (w + 1) ^ (10 * (w / 3 + 2)) := by
      clear ih
      obtain ⟨q, hq⟩ : ∃ q, q = w / 3 + 2 := ⟨_, rfl⟩
      rw [← hq]
      have h14 : 14 * (w + 4) ≤ 15 * (w + 1) := by omega
      have h15_14 : 15 ^ 10 ≤ 2 * 14 ^ 10 := by norm_num
      refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (by decide : 0 < 14) (10 * q))
      calc 14 ^ (10 * q) * (w + 4) ^ (10 * q) = (14 * (w + 4)) ^ (10 * q) := (mul_pow _ _ _).symm
        _ ≤ (15 * (w + 1)) ^ (10 * q) := Nat.pow_le_pow_left h14 _
        _ = (15 ^ 10) ^ q * (w + 1) ^ (10 * q) := by rw [mul_pow, ← pow_mul]
        _ ≤ (2 * 14 ^ 10) ^ q * (w + 1) ^ (10 * q) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h15_14 q)
        _ = 14 ^ (10 * q) * (2 ^ q * (w + 1) ^ (10 * q)) := by
            rw [mul_pow, ← pow_mul, mul_left_comm, mul_assoc]
    have hw_pow : 2 ^ (w / 3 + 2) * (w + 4) ^ 10 ≤ 18 ^ ((w + 3) ^ 2 / 8 - w ^ 2 / 8) := by
      clear ih hrat
      have hdiff : 3 * (w / 4) ≤ (w + 3) ^ 2 / 8 - w ^ 2 / 8 := by
        have h1 : (w + 3) ^ 2 = w ^ 2 + 6 * w + 9 := by ring
        omega
      refine le_trans ?_ (Nat.pow_le_pow_right (by decide) hdiff)
      have hlin : w + 4 ≤ 2 ^ (w / 5 - 2) := by
        have := lin_le_two_pow_sub_two (a := 5) (b := 8) (by omega : 8 ≤ w / 5)
          (by decide) (by decide)
        omega
      have ht_le : (w + 4) ^ 10 ≤ 2 ^ (2 * w - 20) :=
        calc (w + 4) ^ 10 ≤ (2 ^ (w / 5 - 2)) ^ 10 := Nat.pow_le_pow_left hlin 10
          _ = 2 ^ (10 * (w / 5 - 2)) := by rw [← pow_mul, mul_comm]
          _ ≤ 2 ^ (2 * w - 20) := Nat.pow_le_pow_right (by decide) (by omega)
      calc 2 ^ (w / 3 + 2) * (w + 4) ^ 10
          ≤ 2 ^ (w / 3 + 2) * 2 ^ (2 * w - 20) := Nat.mul_le_mul_left _ ht_le
        _ = 2 ^ (w / 3 + 2 + (2 * w - 20)) := (pow_add _ _ _).symm
        _ ≤ 2 ^ (12 * (w / 4)) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = (2 ^ 4) ^ (3 * (w / 4)) := by rw [← pow_mul]; congr 1; ring
        _ ≤ 18 ^ (3 * (w / 4)) := Nat.pow_le_pow_left (by decide) _
    have hsplit : (w + 3) ^ 2 / 8 = w ^ 2 / 8 + ((w + 3) ^ 2 / 8 - w ^ 2 / 8) := by
      clear ih hrat hw_pow
      have : w ^ 2 / 8 ≤ (w + 3) ^ 2 / 8 := Nat.div_le_div_right (Nat.pow_le_pow_left (by omega) 2)
      omega
    rw [show 10 * ((w + 3) / 3 + 2) = 10 * (w / 3 + 2) + 10 by clear ih hrat hw_pow hsplit; omega,
      pow_add]
    calc 6 ^ 20 * ((w + 4) ^ (10 * (w / 3 + 2)) * (w + 4) ^ 10)
        ≤ 6 ^ 20 * ((2 ^ (w / 3 + 2) * (w + 1) ^ (10 * (w / 3 + 2))) * (w + 4) ^ 10) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hrat)
      _ = (6 ^ 20 * (w + 1) ^ (10 * (w / 3 + 2))) * (2 ^ (w / 3 + 2) * (w + 4) ^ 10) :=
          (show ∀ a b c d : ℕ, a * (b * c * d) = (a * c) * (b * d) from
            fun _ _ _ _ => by ring) _ _ _ _
      _ < 18 ^ (w ^ 2 / 8) * 18 ^ ((w + 3) ^ 2 / 8 - w ^ 2 / 8) :=
          lt_of_lt_of_le
            (Nat.mul_lt_mul_of_pos_right ih
              (mul_pos (pow_pos (by decide) _) (pow_pos (by omega) _)))
            (Nat.mul_le_mul_left _ hw_pow)
      _ = 18 ^ ((w + 3) ^ 2 / 8) := by rw [← pow_add, ← hsplit]
  exact nat_step3_induction hbase (fun w hw ih => by
    simpa only [show w + 3 + 1 = w + 4 by omega] using hstep w hw ih) hu

private theorem ss_r4_asymp {u : ℕ} (hu : 53 ≤ u) :
    729 ^ (u ^ 2 / 3) * (2 * (u + 1) ^ 2) ^ 5 * ((u + 1) ^ 2) ^ (10 * (u / 3 + 2)) <
      4096 ^ (u ^ 2 / 3) := by
  have hbase : ∀ w : ℕ, 53 ≤ w → w ≤ 55 →
      729 ^ (w ^ 2 / 3) * (2 * (w + 1) ^ 2) ^ 5 * ((w + 1) ^ 2) ^ (10 * (w / 3 + 2)) <
        4096 ^ (w ^ 2 / 3) := by
    intro w h1 h2
    have h32 : 32 * 729 ^ 3 < 4096 ^ 3 := by norm_num
    have h56 : 56 ^ 3 * 729 ^ 7 < 4096 ^ 7 := by norm_num
    have hstep_base : ∀ (c : ℕ), 3 + 7 * c ≤ w ^ 2 / 3 → 20 * (w / 3 + 2) + 10 ≤ 3 * c →
        729 ^ (w ^ 2 / 3) * (2 * (w + 1) ^ 2) ^ 5 * ((w + 1) ^ 2) ^ (10 * (w / 3 + 2)) <
          4096 ^ (w ^ 2 / 3) := by
      intro c hc1 hc2
      have hE : (2 * (w + 1) ^ 2) ^ 5 * ((w + 1) ^ 2) ^ (10 * (w / 3 + 2)) =
          32 * (w + 1) ^ (20 * (w / 3 + 2) + 10) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add, show (2 : ℕ) ^ 5 = 32 from rfl]
        exact congrArg (fun e => 32 * (w + 1) ^ e) (by clear h32 h56 hc1 hc2; omega)
      rw [mul_assoc, hE]
      obtain ⟨r, hr⟩ : ∃ r, w ^ 2 / 3 = 3 + 7 * c + r := ⟨w ^ 2 / 3 - (3 + 7 * c), by omega⟩
      calc 729 ^ (w ^ 2 / 3) * (32 * (w + 1) ^ (20 * (w / 3 + 2) + 10))
          ≤ 729 ^ (w ^ 2 / 3) * (32 * 56 ^ (3 * c)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 32
              ((Nat.pow_le_pow_left (by omega : w + 1 ≤ 56) _).trans
                (Nat.pow_le_pow_right (by decide) hc2)))
        _ = (32 * 729 ^ 3) * (56 ^ 3 * 729 ^ 7) ^ c * 729 ^ r := by
            rw [hr, pow_add, pow_add, mul_pow, ← pow_mul, ← pow_mul]; ac_rfl
        _ < 4096 ^ 3 * (4096 ^ 7) ^ c * 4096 ^ r :=
            lt_of_lt_of_le
              (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h32
                (pow_pos (mul_pos (pow_pos (by decide : 0 < 56) 3)
                  (pow_pos (by decide : 0 < 729) 7)) c)) (pow_pos (by decide : 0 < 729) r))
              (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_of_lt h56) c))
                (Nat.pow_le_pow_left (by decide) r))
        _ = 4096 ^ (w ^ 2 / 3) := by rw [hr, pow_add, pow_add, ← pow_mul]
    by_cases hw53 : w = 53
    · subst hw53; exact hstep_base 130 (by decide) (by decide)
    · have : 54 ^ 2 ≤ w ^ 2 := Nat.pow_le_pow_left (by omega) 2
      exact hstep_base 137 (by omega) (by omega)
  have hstep : ∀ w : ℕ, 53 ≤ w →
      729 ^ (w ^ 2 / 3) * (2 * (w + 1) ^ 2) ^ 5 * ((w + 1) ^ 2) ^ (10 * (w / 3 + 2)) <
        4096 ^ (w ^ 2 / 3) →
      729 ^ ((w + 3) ^ 2 / 3) * (2 * (w + 4) ^ 2) ^ 5 * ((w + 4) ^ 2) ^ (10 * ((w + 3) / 3 + 2)) <
        4096 ^ ((w + 3) ^ 2 / 3) := by
    intro w hw ih
    obtain ⟨E, hE⟩ : ∃ E, E = 20 * (w / 3 + 2) + 10 := ⟨_, rfl⟩
    obtain ⟨K, hK⟩ : ∃ K, K = 2 * (w / 3) + 5 := ⟨_, rfl⟩
    have hdiv3 : (w + 3) ^ 2 / 3 = w ^ 2 / 3 + (2 * w + 3) := by
      clear ih hbase; rw [show (w + 3) ^ 2 = w ^ 2 + 3 * (2 * w + 3) by ring,
        Nat.add_mul_div_left _ _ (by decide)]
    have hlhs_rw : (2 * (w + 1) ^ 2) ^ 5 * ((w + 1) ^ 2) ^ (10 * (w / 3 + 2)) =
        32 * (w + 1) ^ E := by
      clear ih hbase hdiv3; rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add,
        show (2 : ℕ) ^ 5 = 32 from rfl]; exact congrArg (fun e => 32 * (w + 1) ^ e) (by omega)
    have hlhs_rw3 : (2 * (w + 4) ^ 2) ^ 5 * ((w + 4) ^ 2) ^ (10 * ((w + 3) / 3 + 2)) =
        32 * (w + 4) ^ E * (w + 4) ^ 20 := by
      clear ih hbase hdiv3 hlhs_rw; rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add,
        mul_assoc, ← pow_add, show (2 : ℕ) ^ 5 = 32 from rfl]
      exact congrArg (fun e => 32 * (w + 4) ^ e) (by omega)
    have hrat : (w + 4) ^ E ≤ 2 ^ K * (w + 1) ^ E := by
      clear ih hbase hdiv3 hlhs_rw hlhs_rw3; have hE_le : E ≤ 12 * K := by omega
      refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (by decide : 0 < 53) (12 * K))
      have hsplit53 : 53 ^ (12 * K) = 53 ^ E * 53 ^ (12 * K - E) := by
        rw [← pow_add, Nat.add_sub_of_le hE_le]
      calc 53 ^ (12 * K) * (w + 4) ^ E
          = 53 ^ (12 * K - E) * (53 * (w + 4)) ^ E := by
              rw [hsplit53, mul_pow, mul_assoc, mul_left_comm]
        _ ≤ 56 ^ (12 * K - E) * (56 * (w + 1)) ^ E := Nat.mul_le_mul
            (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by omega) E)
        _ = (56 ^ 12) ^ K * (w + 1) ^ E := by
            rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hE_le, pow_mul]
        _ ≤ (2 * 53 ^ 12) ^ K * (w + 1) ^ E :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) K)
        _ = 53 ^ (12 * K) * (2 ^ K * (w + 1) ^ E) := by
            rw [mul_pow, ← pow_mul, mul_left_comm, mul_assoc]
    have hw_pow : 2 ^ K * (w + 4) ^ 20 ≤ 5 ^ (2 * w + 3) := by
      clear ih hbase hdiv3 hlhs_rw hlhs_rw3 hrat hE
      have hlin : w + 4 ≤ 2 ^ (w / 6 - 2) := by
        have := lin_le_two_pow_sub_two (a := 6) (b := 9) (by omega : 8 ≤ w / 6)
          (by decide) (by decide)
        omega
      calc 2 ^ K * (w + 4) ^ 20 ≤ 2 ^ K * (2 ^ (w / 6 - 2)) ^ 20 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlin 20)
        _ = 2 ^ (K + 20 * (w / 6 - 2)) := by rw [← pow_mul, mul_comm _ 20, ← pow_add]
        _ ≤ 2 ^ (2 * (2 * w + 3)) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 4 ^ (2 * w + 3) := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
        _ ≤ 5 ^ (2 * w + 3) := Nat.pow_le_pow_left (by decide) _
    rw [hdiv3, mul_assoc, hlhs_rw3, pow_add 729, pow_add 4096]; rw [mul_assoc, hlhs_rw] at ih
    calc 729 ^ (w ^ 2 / 3) * 729 ^ (2 * w + 3) * (32 * (w + 4) ^ E * (w + 4) ^ 20)
        ≤ 729 ^ (w ^ 2 / 3) * 729 ^ (2 * w + 3) * (32 * (2 ^ K * (w + 1) ^ E) * (w + 4) ^ 20) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 hrat))
      _ = (729 ^ (w ^ 2 / 3) * (32 * (w + 1) ^ E)) *
            (729 ^ (2 * w + 3) * (2 ^ K * (w + 4) ^ 20)) :=
          (show ∀ a b c d x : ℕ, a * b * (32 * (c * x) * d) = (a * (32 * x)) * (b * (c * d)) from
            fun _ _ _ _ _ => by ring) _ _ _ _ _
      _ < 4096 ^ (w ^ 2 / 3) * (729 ^ (2 * w + 3) * (2 ^ K * (w + 4) ^ 20)) :=
          Nat.mul_lt_mul_of_pos_right ih (mul_pos (pow_pos (by decide) _)
            (mul_pos (pow_pos (by decide) _) (pow_pos (by omega) _)))
      _ ≤ 4096 ^ (w ^ 2 / 3) * (729 ^ (2 * w + 3) * 5 ^ (2 * w + 3)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw_pow)
      _ ≤ 4096 ^ (w ^ 2 / 3) * 4096 ^ (2 * w + 3) :=
          Nat.mul_le_mul_left _ (by rw [← mul_pow]; exact Nat.pow_le_pow_left (by decide) _)
  exact nat_step3_induction hbase (fun w hw ih => by
    rw [show w + 3 + 1 = w + 4 by omega]; exact hstep w hw ih) hu

private theorem ss_r2_large_k {k s : ℕ} (hk : 2001 ≤ k) (hsk : s ^ 4 < k ^ 3) :
    (s + 1) ^ (10 * (s / 3 + 2)) < 75 ^ k := by
  have h75 : 2 ^ (6 * k) < 75 ^ k := by
    calc 2 ^ (6 * k) = (2 ^ 6) ^ k := pow_mul 2 6 k
      _ < 75 ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
  refine lt_of_le_of_lt ?_ h75
  have hpow_6k : ∀ d : ℕ, s + 1 ≤ 2 ^ d → d * (10 * (s / 3 + 2)) ≤ 6 * k →
      (s + 1) ^ (10 * (s / 3 + 2)) ≤ 2 ^ (6 * k) := fun d h1 h2 => by
    calc (s + 1) ^ (10 * (s / 3 + 2))
        ≤ (2 ^ d) ^ (10 * (s / 3 + 2)) := Nat.pow_le_pow_left h1 _
      _ = 2 ^ (d * (10 * (s / 3 + 2))) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (6 * k) := Nat.pow_le_pow_right (by decide) h2
  by_cases hs144 : s ≤ 144
  · exact hpow_6k 8 (by omega) (by omega)
  · by_cases hs511 : s ≤ 511
    · have h3 : (5 * s + 30) ^ 3 ≤ s ^ 4 := by
        obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show 145 ≤ s by omega)
        exact le_trans
          (Nat.le_add_right _ (u ^ 4 + 455 * u ^ 3 + 69525 * u ^ 2 + 3644125 * u + 11681750))
          (le_of_eq (by ring))
      have h5k : 5 * s + 30 < k := by
        by_contra hge
        have := Nat.pow_le_pow_left (show k ≤ 5 * s + 30 by omega) 3
        omega
      exact hpow_6k 9 (by omega) (by omega)
    · set b := Nat.log 2 s
      have hb9 : 9 ≤ b := Nat.le_log_of_pow_le (by decide) (by omega)
      have hbs : 2 ^ b ≤ s := Nat.pow_log_le_self 2 (by omega)
      have hsb : s + 1 ≤ 2 ^ (b + 1) := Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by decide) s)
      have h8 : 8 * (b + 1) ^ 3 ≤ 27 * 2 ^ b :=
        mul_succ_cube_le_mul_two_pow (a := 8) (b := 27) (m₀ := 9) (by decide) hb9 (by decide)
      have h6k : 10 * (b + 1) * (s / 3 + 2) ≤ 6 * k := by
        have hlin : 10 * (b + 1) * (s / 3 + 2) ≤ 4 * (b + 1) * s := by
          have : 10 * (s / 3 + 2) ≤ 4 * s := by omega
          have hmul := Nat.mul_le_mul_left (b + 1) this
          calc 10 * (b + 1) * (s / 3 + 2) = (b + 1) * (10 * (s / 3 + 2)) := by ring
            _ ≤ (b + 1) * (4 * s) := hmul
            _ = 4 * (b + 1) * s := by ring
        have hcube : (4 * (b + 1) * s) ^ 3 ≤ (6 * k) ^ 3 := by
          calc (4 * (b + 1) * s) ^ 3 = 8 * (8 * (b + 1) ^ 3) * s ^ 3 := by ring
            _ ≤ 8 * (27 * 2 ^ b) * s ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 h8)
            _ ≤ 8 * (27 * s) * s ^ 3 := Nat.mul_le_mul_right _
                (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left 27 hbs))
            _ = 216 * s ^ 4 := by ring
            _ ≤ 216 * k ^ 3 := Nat.mul_le_mul_left 216 (le_of_lt hsk)
            _ = (6 * k) ^ 3 := by ring
        by_contra hgt
        have := Nat.pow_lt_pow_left (show 6 * k < 4 * (b + 1) * s by omega) (by decide : 3 ≠ 0)
        omega
      exact hpow_6k (b + 1) hsb (by rw [← mul_assoc, mul_comm (b + 1) 10]; exact h6k)

private theorem ss_prime_ladder {k n : ℕ}
    (hreg : (8 ≤ k ∧ k ≤ 253 ∧ k ≤ n ∧ n < 7 * k) ∨ (254 ≤ k ∧ k ≤ 936 ∧ k ≤ n ∧ n < 2 * k)) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ n + k := by
  let ps : List ℕ :=
    [11, 19, 23, 31, 37, 43, 47, 53, 61, 67, 73, 83, 89, 101, 113, 127, 139, 157, 179, 199,
     227, 257, 293, 331, 379, 433, 491, 557, 631, 719, 821, 937, 1069, 1217, 1381, 1579,
     1783, 1987]
  let step (a : ℕ) : ℕ := a + if a < 1771 then max 8 (a / 7 + 1) else max 254 (a / 2 + 1)
  have hstep_le : ∀ a : ℕ, a ≤ n → step a ≤ n + k := by
    intro a ha
    dsimp only [step]
    split_ifs <;> rcases hreg with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
  have hch : ps.foldr (fun p acc => fun a => decide (p ≤ step a) && acc p)
      (fun a => decide (1872 ≤ a)) 8 = true := rfl
  have hpr : ∀ p ∈ ps, p.Prime := by
    repeat (first | exact List.forall_mem_nil _ | refine List.forall_mem_cons.mpr ⟨by norm_num, ?_⟩)
  obtain ⟨lo, p, hlo, hp, hnp, hple⟩ := exists_mem_of_ladder id
    (fun a p => decide (p ≤ step a)) 1872 (n := n)
    (by rcases hreg with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega) 8 ps
    (by rcases hreg with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega) hch
  exact ⟨p, hpr p hp, hnp, (of_decide_eq_true hple).trans (hstep_le lo hlo)⟩

/-- J. J. Sylvester (1892) and I. Schur's (1929) theorem: for every `1 ≤ k ≤ n`, the product of `k`
consecutive integers `(n + 1)(n + 2) ⋯ (n + k)` — and equivalently the binomial coefficient
`(n + k).choose k` — possesses a prime divisor strictly greater than `k`. -/
theorem sylvester_schur_theorem {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ ∏ j ∈ Finset.Icc 1 k, (n + j)) ∧
      (∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ (n + k).choose k) := by
  have hiff_dvd : ∀ p : ℕ, p.Prime → k < p →
      (p ∣ ∏ j ∈ Finset.Icc 1 k, (n + j) ↔ p ∣ (n + k).choose k) := by
    intro p hp hkp
    rw [← choose_add_mul_factorial n k]
    have hcop : Nat.Coprime p k.factorial :=
      hp.coprime_iff_not_dvd.mpr fun hd => by
        have := (Nat.Prime.dvd_factorial hp).mp hd
        omega
    exact ⟨fun hd => hcop.dvd_of_dvd_mul_right hd, fun hd => dvd_mul_of_dvd_left hd _⟩
  suffices hex : ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ (n + k).choose k by
    obtain ⟨p, hp, hkp, hd⟩ := hex
    exact ⟨⟨p, hp, hkp, (hiff_dvd p hp hkp).mpr hd⟩, ⟨p, hp, hkp, hd⟩⟩
  have hfrom_Icc : (∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ n + k) →
      ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ (n + k).choose k := by
    rintro ⟨p, hp, h1, h2⟩
    have hkp : k < p := by omega
    refine ⟨p, hp, hkp, (hiff_dvd p hp hkp).mp ?_⟩
    have hmem : p - n ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hdvd := Finset.dvd_prod_of_mem (fun j => n + j) hmem
    rwa [Nat.add_sub_of_le (le_of_lt h1)] at hdvd
  have hfrom_mem : ∀ p : ℕ, p.Prime → k < p → (∃ j ∈ Finset.Icc 1 k, p ∣ n + j) →
      ∃ q : ℕ, q.Prime ∧ k < q ∧ q ∣ (n + k).choose k := by
    rintro p hp hkp ⟨j, hj, hpd⟩
    exact ⟨p, hp, hkp, (hiff_dvd p hp hkp).mp (hpd.trans (Finset.dvd_prod_of_mem _ hj))⟩
  set m := n + k with hm_def
  have hm2k : 2 * k ≤ m := by omega
  -- Case 1: k = 1 or k = 2
  by_cases hk1 : k = 1
  · subst hk1
    have hmf := Nat.minFac_prime (by omega : n + 1 ≠ 1)
    exact hfrom_mem (n + 1).minFac hmf hmf.one_lt
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, Nat.minFac_dvd (n + 1)⟩
  · by_cases hk2 : k = 2
    · subst hk2
      have hodd_hit : ∀ j ∈ Finset.Icc 1 2, (n + j) % 2 = 1 →
          ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ∣ (n + 2).choose 2 := by
        intro j hj hodd
        have hmf := Nat.minFac_prime (by have := (Finset.mem_Icc.mp hj).left; omega : n + j ≠ 1)
        have hgt2 : 2 < (n + j).minFac := by
          have hne2 : (n + j).minFac ≠ 2 := fun h2 => by
            have := h2 ▸ Nat.minFac_dvd (n + j); omega
          have := hmf.two_le; omega
        exact hfrom_mem (n + j).minFac hmf hgt2 ⟨j, hj, Nat.minFac_dvd (n + j)⟩
      rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
      · exact hodd_hit 1 (by decide) (by omega)
      · exact hodd_hit 2 (by decide) (by omega)
    · -- Case 2: 3 ≤ k ≤ 7
      have hk3 : 3 ≤ k := by omega
      by_cases hk7 : k ≤ 7
      · by_cases hn16 : n ≤ 16
        · have hsmall : ∀ j ∈ Finset.Icc 3 7, ∀ a ∈ Finset.Icc j 16,
              ∃ p ∈ ({5, 7, 11, 13, 17} : Finset ℕ), j < p ∧ ∃ i ∈ Finset.Icc 1 j, p ∣ a + i := by
            decide
          have hpr5 : ∀ p ∈ ({5, 7, 11, 13, 17} : Finset ℕ), p.Prime := by decide
          obtain ⟨p, hp, hkp, hj⟩ := hsmall k (Finset.mem_Icc.mpr ⟨hk3, hk7⟩)
            n (Finset.mem_Icc.mpr ⟨hkn, hn16⟩)
          exact hfrom_mem p (hpr5 p hp) hkp hj
        · by_contra hno
          push Not at hno
          have hA := (choose_bound_A_and_B hk (by omega : k ≤ m) hno).left
          have htab : ∀ j ∈ Finset.Icc 3 7,
              ((Finset.range (j + 1)).filter Nat.Prime).card ≤ j ∧
              (17 + j) ^ ((Finset.range (j + 1)).filter Nat.Prime).card < (17 + j).choose j := by
            decide
          obtain ⟨hr, hlt⟩ := htab k (Finset.mem_Icc.mpr ⟨hk3, hk7⟩)
          have hgt := choose_gt_pow_of_le (m₁ := 17 + k) (m₂ := m) hr hk (by omega) (by omega) hlt
          omega
      · -- Case 3: 8 ≤ k ≤ 12
        by_cases hk12 : k ≤ 12
        · by_cases hn7k : n < 7 * k
          · exact hfrom_Icc (ss_prime_ladder (Or.inl ⟨by omega, by omega, hkn, hn7k⟩))
          · by_contra hno
            push Not at hno
            have hA := (choose_bound_A_and_B hk (by omega : k ≤ m) hno).left
            have htab : ∀ j ∈ Finset.Icc 8 12,
                ((Finset.range (j + 1)).filter Nat.Prime).card ≤ 5 ∧ 10 * (8 * j) ^ 5 < 18 ^ j := by
              decide
            obtain ⟨hpi5, h18⟩ := htab k (Finset.mem_Icc.mpr ⟨by omega, hk12⟩)
            have h10 := ten_mul_choose_eight_ge k
            have hgt := choose_gt_pow_of_le (r := 5) (m₁ := 8 * k) (m₂ := m) (by omega) hk
              (by omega) (by omega) (by omega)
            have hA' : m.choose k ≤ m ^ 5 := hA.trans (Nat.pow_le_pow_right (by omega) hpi5)
            omega
        · -- Now 13 ≤ k!
          by_cases hlad1 : k ≤ 253 ∧ n < 7 * k
          · exact hfrom_Icc (ss_prime_ladder (Or.inl ⟨by omega, hlad1.left, hkn, hlad1.right⟩))
          · by_cases hlad2 : k ≤ 936 ∧ n < 2 * k
            · exact hfrom_Icc (ss_prime_ladder (Or.inr ⟨by omega, hlad2.left, hkn, hlad2.right⟩))
            · -- Remaining cases: proof by contradiction from Bound A or Bound B!
              by_contra hno
              push Not at hno
              obtain ⟨hA, hB⟩ := choose_bound_A_and_B hk (by omega : k ≤ m) hno
              have hpi_k := card_primes_le_four_fifteenths_add_four k
              have hpi_s := card_primes_le_div_three_add_two (Nat.sqrt m)
              have hprim := (primorial_pow_five_lt_and_lt_four_pow hk).left
              by_cases hm8k : 8 * k ≤ m
              · -- Region m ≥ 8 * k
                clear hiff_dvd hfrom_Icc hfrom_mem hno
                by_cases hk2000 : k ≤ 2000
                · -- 13 ≤ k ≤ 2000, m ≥ 8 * k: use 10 * C(8k, k) ≥ 18^k + monotonicity!
                  have h18_gt : 10 * (8 * k) ^ (4 * k / 15 + 4) < 18 ^ k := by
                    clear hA hB hpi_k hpi_s hprim hm8k hm2k hkn
                    have hrat_lem : ∀ (lo B ratio : ℕ), 1 ≤ lo → lo ≤ k → 8 * k ≤ B →
                        ratio * B ^ 4 ≤ 18 ^ 15 → 10 ^ 15 * B ^ 60 < ratio ^ lo →
                        10 * (8 * k) ^ (4 * k / 15 + 4) < 18 ^ k := by
                      intro lo B ratio hlo1 hlo hB hmul hbase
                      have hBpos : 0 < B := by omega
                      have hrpos : 0 < ratio := by
                        rcases Nat.eq_zero_or_pos ratio with rfl | h
                        · rw [zero_pow (by omega)] at hbase; omega
                        · exact h
                      have h15 : (10 * (8 * k) ^ (4 * k / 15 + 4)) ^ 15 < (18 ^ k) ^ 15 := by
                        have h4k : 15 * (4 * k / 15 + 4) ≤ 4 * k + 60 := by omega
                        calc (10 * (8 * k) ^ (4 * k / 15 + 4)) ^ 15
                            ≤ (10 * B ^ (4 * k / 15 + 4)) ^ 15 :=
                              Nat.pow_le_pow_left (Nat.mul_le_mul_left 10
                                (Nat.pow_le_pow_left hB _)) 15
                          _ = 10 ^ 15 * B ^ (15 * (4 * k / 15 + 4)) := by
                              rw [mul_pow, ← pow_mul, mul_comm _ 15]
                          _ ≤ 10 ^ 15 * B ^ (4 * k + 60) :=
                              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hBpos h4k)
                          _ = (10 ^ 15 * B ^ 60) * (B ^ 4) ^ k := by
                              rw [pow_add, ← pow_mul]; ac_rfl
                          _ < ratio ^ lo * (B ^ 4) ^ k :=
                              Nat.mul_lt_mul_of_pos_right hbase (pow_pos (pow_pos hBpos 4) k)
                          _ ≤ ratio ^ k * (B ^ 4) ^ k :=
                              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hrpos hlo)
                          _ = (ratio * B ^ 4) ^ k := (mul_pow _ _ k).symm
                          _ ≤ (18 ^ 15) ^ k := Nat.pow_le_pow_left hmul k
                          _ = (18 ^ k) ^ 15 := by rw [← pow_mul, ← pow_mul, mul_comm]
                      by_contra hge
                      have := Nat.pow_le_pow_left (show 18 ^ k ≤ 10 * (8 * k) ^ (4 * k / 15 + 4)
                        by omega) 15
                      omega
                    by_cases hk18 : k ≤ 18
                    · interval_cases k <;> norm_num
                    · by_cases hk30 : k ≤ 30
                      · exact hrat_lem 19 240 2033492662 (by decide) (by omega) (by omega)
                          (by norm_num) (by norm_num)
                      · by_cases hk64 : k ≤ 64
                        · exact hrat_lem 31 512 98176542 (by decide) (by omega) (by omega)
                            (by norm_num) (by norm_num)
                        · by_cases hk250 : k ≤ 250
                          · exact hrat_lem 65 2000 421665 (by decide) (by omega) (by omega)
                              (by norm_num) (by norm_num)
                          · exact hrat_lem 251 16000 102 (by decide) (by omega) (by omega)
                              (by norm_num) (by norm_num)
                  have hc8 : (8 * k) ^ (4 * k / 15 + 4) < (8 * k).choose k := by
                    have h10 := ten_mul_choose_eight_ge k
                    omega
                  have hgt := choose_gt_pow_of_le (r := 4 * k / 15 + 4) (m₁ := 8 * k) (m₂ := m)
                    (by omega) hk (by omega) hm8k hc8
                  have hA' : m.choose k ≤ m ^ (4 * k / 15 + 4) :=
                    hA.trans (Nat.pow_le_pow_right (by omega) hpi_k)
                  omega
                · -- k ≥ 2001, m ≥ 8 * k: split m^2 ≥ k^3 (Bound A) vs m^2 < k^3 (Bound B)!
                  have hk2001 : 2001 ≤ k := by omega
                  by_cases hm3 : k ^ 3 ≤ m ^ 2
                  · have hmk := choose_mul_pow_ge (show k ≤ m by omega)
                    have hA' : m.choose k ≤ m ^ (4 * k / 15 + 4) :=
                      hA.trans (Nat.pow_le_pow_right (by omega) hpi_k)
                    have hmk' : m ^ k ≤ k ^ k * m ^ (4 * k / 15 + 4) :=
                      hmk.trans (Nat.mul_le_mul_left _ hA')
                    have hsub : m ^ (k - (4 * k / 15 + 4)) ≤ k ^ k := by
                      refine Nat.le_of_mul_le_mul_right ?_
                        (pow_pos (by omega : 0 < m) (4 * k / 15 + 4))
                      rw [← pow_add, Nat.sub_add_cancel (by omega)]
                      exact hmk'
                    have hsq : (m ^ (k - (4 * k / 15 + 4))) ^ 2 ≤ (k ^ k) ^ 2 :=
                      Nat.pow_le_pow_left hsub 2
                    have hgt : k ^ (2 * k) < (m ^ 2) ^ (k - (4 * k / 15 + 4)) := by
                      calc k ^ (2 * k) < k ^ (3 * (k - (4 * k / 15 + 4))) :=
                            Nat.pow_lt_pow_right (by omega) (by omega)
                        _ = (k ^ 3) ^ (k - (4 * k / 15 + 4)) := pow_mul _ _ _
                        _ ≤ (m ^ 2) ^ (k - (4 * k / 15 + 4)) := Nat.pow_le_pow_left hm3 _
                    have hsq' : (m ^ 2) ^ (k - (4 * k / 15 + 4)) ≤ k ^ (2 * k) := by
                      calc (m ^ 2) ^ (k - (4 * k / 15 + 4))
                          = (m ^ (k - (4 * k / 15 + 4))) ^ 2 := by
                            rw [← pow_mul, ← pow_mul, mul_comm]
                        _ ≤ (k ^ k) ^ 2 := hsq
                        _ = k ^ (2 * k) := by rw [← pow_mul, mul_comm]
                    omega
                  · have hsk : Nat.sqrt m ^ 4 < k ^ 3 := by
                      have hsq : Nat.sqrt m ^ 2 ≤ m := by simpa only [sq] using Nat.sqrt_le m
                      have h4 : Nat.sqrt m ^ 4 ≤ m ^ 2 := by
                        calc Nat.sqrt m ^ 4 = (Nat.sqrt m ^ 2) ^ 2 := by ring
                          _ ≤ m ^ 2 := Nat.pow_le_pow_left hsq 2
                      omega
                    have hcb8 : 8 ^ k ≤ m.choose k := choose_ge_pow_of_mul_le hm8k
                    have hB5 : (8 ^ k) ^ 5 < (m ^ (Nat.sqrt m / 3 + 2)) ^ 5 * 432 ^ k := by
                      have h1 : m.choose k ≤ m ^ (Nat.sqrt m / 3 + 2) * primorial k :=
                        hB.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hpi_s))
                      calc (8 ^ k) ^ 5 ≤ m.choose k ^ 5 := Nat.pow_le_pow_left hcb8 5
                        _ ≤ (m ^ (Nat.sqrt m / 3 + 2) * primorial k) ^ 5 := Nat.pow_le_pow_left h1 5
                        _ = (m ^ (Nat.sqrt m / 3 + 2)) ^ 5 * primorial k ^ 5 := mul_pow _ _ 5
                        _ < (m ^ (Nat.sqrt m / 3 + 2)) ^ 5 * 432 ^ k :=
                            Nat.mul_lt_mul_of_pos_left hprim (pow_pos (pow_pos (by omega) _) 5)
                    have h75_lt : 75 ^ k < (Nat.sqrt m + 1) ^ (10 * (Nat.sqrt m / 3 + 2)) := by
                      have hm_lt : m < (Nat.sqrt m + 1) ^ 2 := by
                        simpa only [sq] using Nat.lt_succ_sqrt m
                      refine Nat.lt_of_mul_lt_mul_right (a := 432 ^ k) ?_
                      calc 75 ^ k * 432 ^ k = (75 * 432) ^ k := (mul_pow _ _ k).symm
                        _ ≤ (8 ^ 5) ^ k := Nat.pow_le_pow_left (by decide) k
                        _ = (8 ^ k) ^ 5 := by rw [← pow_mul, ← pow_mul, mul_comm]
                        _ < (m ^ (Nat.sqrt m / 3 + 2)) ^ 5 * 432 ^ k := hB5
                        _ ≤ (((Nat.sqrt m + 1) ^ 2) ^ (Nat.sqrt m / 3 + 2)) ^ 5 * 432 ^ k :=
                            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
                              (Nat.pow_le_pow_left (le_of_lt hm_lt) _) 5)
                        _ = (Nat.sqrt m + 1) ^ (10 * (Nat.sqrt m / 3 + 2)) * 432 ^ k := by
                            rw [← pow_mul, ← pow_mul]; congr 2; ring
                    have hasymp := ss_r2_large_k hk2001 hsk
                    omega
              · -- Region m < 8 * k! Note k ≥ 254 (since 13 ≤ k ≤ 253 & m < 8k handled by hlad1)
                clear hiff_dvd hfrom_Icc hfrom_mem hno hA hpi_k
                have hk254 : 254 ≤ k := by omega
                by_cases hm3k : 3 * k ≤ m
                · -- Region 3 * k ≤ m < 8 * k, k ≥ 254
                  have hch_mono : (3 * k).choose k ≤ m.choose k := Nat.choose_le_choose k hm3k
                  have h6k : 6 ^ k ≤ 6 ^ 4 * m.choose k :=
                    (six_pow_four_mul_choose_three_ge k).trans (Nat.mul_le_mul_left _ hch_mono)
                  have hB5 : (6 ^ k) ^ 5 <
                      (6 ^ 4) ^ 5 * (m ^ (Nat.sqrt m / 3 + 2)) ^ 5 * 432 ^ k := by
                    have h1 : m.choose k ≤ m ^ (Nat.sqrt m / 3 + 2) * primorial k :=
                      hB.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hpi_s))
                    calc (6 ^ k) ^ 5 ≤ (6 ^ 4 * m.choose k) ^ 5 := Nat.pow_le_pow_left h6k 5
                      _ ≤ (6 ^ 4 * (m ^ (Nat.sqrt m / 3 + 2) * primorial k)) ^ 5 :=
                          Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h1) 5
                      _ = (6 ^ 4) ^ 5 * (m ^ (Nat.sqrt m / 3 + 2)) ^ 5 * primorial k ^ 5 := by
                          rw [mul_pow, mul_pow]; ac_rfl
                      _ < (6 ^ 4) ^ 5 * (m ^ (Nat.sqrt m / 3 + 2)) ^ 5 * 432 ^ k :=
                          Nat.mul_lt_mul_of_pos_left hprim
                            (mul_pos (pow_pos (by decide) 5) (pow_pos (pow_pos (by omega) _) 5))
                  set u := Nat.sqrt (8 * k)
                  obtain ⟨hu45, hu_k, hm_lt, hsq_le⟩ :=
                    sqrt_mul_bounds (a := 8) (k := k) (m := m) (b := 45)
                      (by decide) (by omega) (by omega)
                  have h18_lt : 18 ^ (u ^ 2 / 8) < 6 ^ 20 * (u + 1) ^ (10 * (u / 3 + 2)) := by
                    refine Nat.lt_of_mul_lt_mul_right (a := 432 ^ k) ?_
                    calc 18 ^ (u ^ 2 / 8) * 432 ^ k
                        ≤ 18 ^ k * 432 ^ k :=
                          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hu_k)
                      _ = (18 * 432) ^ k := (mul_pow 18 432 k).symm
                      _ = (6 ^ k) ^ 5 := by
                          rw [show (18 * 432 : ℕ) = 6 ^ 5 by decide, ← pow_mul, ← pow_mul, mul_comm]
                      _ < (6 ^ 4) ^ 5 * (m ^ (Nat.sqrt m / 3 + 2)) ^ 5 * 432 ^ k := hB5
                      _ ≤ 6 ^ 20 * (((u + 1) ^ 2) ^ (u / 3 + 2)) ^ 5 * 432 ^ k := by
                          rw [← pow_mul 6 4 5]
                          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
                            (Nat.pow_le_pow_left ?_ 5))
                          calc m ^ (Nat.sqrt m / 3 + 2)
                              ≤ m ^ (u / 3 + 2) := Nat.pow_le_pow_right (by omega) (by omega)
                            _ ≤ ((u + 1) ^ 2) ^ (u / 3 + 2) :=
                                Nat.pow_le_pow_left (le_of_lt hm_lt) _
                      _ = 6 ^ 20 * (u + 1) ^ (10 * (u / 3 + 2)) * 432 ^ k := by
                          rw [← pow_mul, ← pow_mul, show 2 * ((u / 3 + 2) * 5) = 10 * (u / 3 + 2) by
                            omega]
                  exact lt_asymm h18_lt (ss_r3_asymp hu45)
                · -- Region 2 * k ≤ m < 3 * k, k ≥ 937
                  have hk937 : 937 ≤ k := by omega
                  have hch_mono : k.centralBinom ≤ m.choose k := by
                    rw [Nat.centralBinom_eq_two_mul_choose]
                    exact Nat.choose_le_choose k hm2k
                  have h4k' : 4 ^ (2 * k) ≤ 4 * k * m.choose k ^ 2 :=
                    (four_pow_le_four_mul_centralBinom_sq hk).trans
                      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hch_mono 2))
                  have hB10 : (4 ^ (2 * k)) ^ 5 <
                      (4 * k) ^ 5 * (m ^ (Nat.sqrt m / 3 + 2)) ^ 10 * (432 ^ k) ^ 2 := by
                    have h1 : m.choose k ≤ m ^ (Nat.sqrt m / 3 + 2) * primorial k :=
                      hB.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hpi_s))
                    calc (4 ^ (2 * k)) ^ 5 ≤ (4 * k * m.choose k ^ 2) ^ 5 :=
                          Nat.pow_le_pow_left h4k' 5
                      _ ≤ (4 * k * (m ^ (Nat.sqrt m / 3 + 2) * primorial k) ^ 2) ^ 5 :=
                          Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)) 5
                      _ = (4 * k) ^ 5 * (m ^ (Nat.sqrt m / 3 + 2)) ^ 10 *
                            (primorial k ^ 5) ^ 2 := by
                          rw [mul_pow (4 * k), mul_pow (m ^ _), mul_pow ((m ^ _) ^ 2),
                            ← pow_mul (m ^ _), ← pow_mul (primorial k), ← pow_mul (primorial k),
                            show 2 * 5 = 10 from rfl]
                          exact (mul_assoc _ _ _).symm
                      _ < (4 * k) ^ 5 * (m ^ (Nat.sqrt m / 3 + 2)) ^ 10 * (432 ^ k) ^ 2 :=
                          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hprim (by decide))
                            (mul_pos (pow_pos (by omega) 5) (pow_pos (pow_pos (by omega) _) 10))
                  set u := Nat.sqrt (3 * k)
                  obtain ⟨hu53, hu_k, hm_lt, hsq_le⟩ :=
                    sqrt_mul_bounds (a := 3) (k := k) (m := m) (b := 53)
                      (by decide) (by omega) (by omega)
                  have h4k_le : 4 * k ≤ 2 * (u + 1) ^ 2 := by
                    have h1 : 3 * k < (u + 1) ^ 2 := by
                      simpa only [sq] using Nat.lt_succ_sqrt (3 * k)
                    omega
                  have h4096_lt : 4096 ^ (u ^ 2 / 3) <
                      729 ^ (u ^ 2 / 3) * (2 * (u + 1) ^ 2) ^ 5 *
                        ((u + 1) ^ 2) ^ (10 * (u / 3 + 2)) := by
                    clear hB hpi_s hprim hch_mono h4k'
                    have hdiv1 : 256 ^ k * 4096 ^ k = (4 ^ (2 * k)) ^ 5 := by
                      rw [← mul_pow, show (256 * 4096 : ℕ) = 4 ^ 10 by decide, ← pow_mul,
                        ← pow_mul, show 10 * k = 2 * k * 5 by omega]
                    have hdiv2 : (432 ^ k) ^ 2 = 256 ^ k * 729 ^ k := by
                      rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow,
                        show (256 * 729 : ℕ) = 432 ^ 2 by decide]
                    have h4096_k : 4096 ^ k < 729 ^ k * (4 * k) ^ 5 *
                        (m ^ (Nat.sqrt m / 3 + 2)) ^ 10 := by
                      refine Nat.lt_of_mul_lt_mul_left (a := 256 ^ k) ?_
                      calc 256 ^ k * 4096 ^ k = (4 ^ (2 * k)) ^ 5 := hdiv1
                        _ < (4 * k) ^ 5 * (m ^ (Nat.sqrt m / 3 + 2)) ^ 10 * (432 ^ k) ^ 2 := hB10
                        _ = 256 ^ k * (729 ^ k * (4 * k) ^ 5 *
                              (m ^ (Nat.sqrt m / 3 + 2)) ^ 10) := by rw [hdiv2]; ac_rfl
                    refine Nat.lt_of_mul_lt_mul_right (a := 729 ^ (k - u ^ 2 / 3)) ?_
                    calc 4096 ^ (u ^ 2 / 3) * 729 ^ (k - u ^ 2 / 3)
                        ≤ 4096 ^ (u ^ 2 / 3) * 4096 ^ (k - u ^ 2 / 3) :=
                          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
                      _ = 4096 ^ k := by rw [← pow_add, Nat.add_sub_of_le hu_k]
                      _ < 729 ^ k * (4 * k) ^ 5 * (m ^ (Nat.sqrt m / 3 + 2)) ^ 10 := h4096_k
                      _ ≤ 729 ^ k * (2 * (u + 1) ^ 2) ^ 5 *
                            (((u + 1) ^ 2) ^ (u / 3 + 2)) ^ 10 := by
                          refine Nat.mul_le_mul (Nat.mul_le_mul_left _
                            (Nat.pow_le_pow_left h4k_le 5)) (Nat.pow_le_pow_left ?_ 10)
                          calc m ^ (Nat.sqrt m / 3 + 2)
                              ≤ m ^ (u / 3 + 2) := Nat.pow_le_pow_right (by omega) (by omega)
                            _ ≤ ((u + 1) ^ 2) ^ (u / 3 + 2) :=
                                Nat.pow_le_pow_left (le_of_lt hm_lt) _
                      _ = 729 ^ (u ^ 2 / 3) * (2 * (u + 1) ^ 2) ^ 5 *
                            ((u + 1) ^ 2) ^ (10 * (u / 3 + 2)) * 729 ^ (k - u ^ 2 / 3) := by
                          rw [← pow_mul, mul_comm (u / 3 + 2) 10,
                            show 729 ^ k = 729 ^ (u ^ 2 / 3) * 729 ^ (k - u ^ 2 / 3) by
                              rw [← pow_add, Nat.add_sub_of_le hu_k]]
                          ac_rfl
                  exact lt_asymm h4096_lt (ss_r4_asymp hu53)

/-! ### 3. Elementary quadratic and small-moduli Dirichlet progressions (zero `Real`/`Complex`) -/

private theorem quadAlg_charP (q : ℕ) : CharP (QuadraticAlgebra (ZMod q) (-1) 0) q := by
  refine ⟨fun n => ?_⟩
  constructor
  · intro h
    have hre : (n : ZMod q) = 0 := congrArg QuadraticAlgebra.re h
    exact (ZMod.natCast_eq_zero_iff n q).mp hre
  · intro h
    ext
    · exact (ZMod.natCast_eq_zero_iff n q).mpr h
    · rfl

private theorem quadAlg_pow_re {q : ℕ} (hq : q.Prime) (c : ZMod q) :
    (⟨c, 0⟩ : QuadraticAlgebra (ZMod q) (-1) 0) ^ q = ⟨c, 0⟩ := by
  have : Fact q.Prime := ⟨hq⟩
  have hC : (⟨c, 0⟩ : QuadraticAlgebra (ZMod q) (-1) 0) =
      algebraMap (ZMod q) (QuadraticAlgebra (ZMod q) (-1) 0) c := rfl
  rw [hC, ← map_pow, ZMod.pow_card]

private theorem quadAlg_pow_mod {q d : ℕ} {z : QuadraticAlgebra (ZMod q) (-1) 0}
    (hz : z ^ d = 1) (n : ℕ) : z ^ n = z ^ (n % d) := by
  conv_lhs => rw [← Nat.div_add_mod n d]
  rw [pow_add, pow_mul, hz, one_pow, one_mul]

private theorem quadAlg_pow_i {q k : ℕ} {z : QuadraticAlgebra (ZMod q) (-1) 0}
    (hz : z ^ k = ⟨0, 1⟩) : z ^ (2 * k) = -1 ∧ z ^ (4 * k) = 1 := by
  have h2 : z ^ (2 * k) = -1 := by
    calc z ^ (2 * k) = (z ^ k) ^ 2 := by rw [mul_comm, pow_mul]
      _ = (⟨0, 1⟩ : QuadraticAlgebra (ZMod q) (-1) 0) ^ 2 := by rw [hz]
      _ = -1 := by
          rw [sq]
          ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
            QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_one,
            QuadraticAlgebra.im_one] <;> ring
  refine ⟨h2, ?_⟩
  calc z ^ (4 * k) = (z ^ (2 * k)) ^ 2 := by rw [← pow_mul]; congr 1; ring
    _ = (-1 : QuadraticAlgebra (ZMod q) (-1) 0) ^ 2 := by rw [h2]
    _ = 1 := neg_one_sq

private theorem not_dvd_of_coprime_dvd {a d m : ℕ} (hcop : Nat.Coprime a m) (hd : d ∣ m)
    (hd1 : 1 < d) : ¬ d ∣ a := fun hda => by
  have h1 := Nat.dvd_gcd hda hd
  rw [hcop] at h1
  have := Nat.le_of_dvd (by decide) h1
  omega

private theorem zmod_natCast_ne_zero_of_lt {q a : ℕ} (ha : 0 < a) (hlt : a < q) :
    (a : ZMod q) ≠ 0 := fun h0 => by
  have := Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff a q).mp h0)
  omega

private theorem orderOf_dvd_sub_one_of_pow {q n : ℕ} (hq : q.Prime) {x : ZMod q}
    (hx0 : x ≠ 0) (hn : 0 < n) (hpow : x ^ n = 1)
    (hmin : ∀ d, 0 < d → d < n → d ∣ n → x ^ d ≠ 1) : n ∣ q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hdvd : orderOf x ∣ n := orderOf_dvd_of_pow_eq_one hpow
  have hpos : 0 < orderOf x :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hpow⟩)
  have hle : orderOf x ≤ n := Nat.le_of_dvd hn hdvd
  have hord : orderOf x = n := by
    by_contra hne
    exact hmin (orderOf x) hpos (lt_of_le_of_ne hle hne) hdvd (pow_orderOf_eq_one x)
  exact hord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx0)

private theorem quadAlg_frob_sum {q d : ℕ} (hq : q.Prime)
    (ζ : QuadraticAlgebra (ZMod q) (-1) 0) (x : ZMod q)
    (hsum : ζ + ζ ^ d = ⟨x, 0⟩) : ζ ^ q + ζ ^ (d * q) = ⟨x, 0⟩ := by
  have : Fact q.Prime := ⟨hq⟩
  have : CharP (QuadraticAlgebra (ZMod q) (-1) 0) q := quadAlg_charP q
  calc ζ ^ q + ζ ^ (d * q) = ζ ^ q + (ζ ^ d) ^ q := by rw [pow_mul]
    _ = (ζ + ζ ^ d) ^ q := (add_pow_char ζ (ζ ^ d) q).symm
    _ = (⟨x, 0⟩ : QuadraticAlgebra (ZMod q) (-1) 0) ^ q := by rw [hsum]
    _ = ⟨x, 0⟩ := quadAlg_pow_re hq x

private theorem quadAlg_frob_or_eq {q k d m : ℕ} (hq : q.Prime) (h2ne : (2 : ZMod q) ≠ 0)
    {ζ : QuadraticAlgebra (ZMod q) (-1) 0} {y : ZMod q} (hy : y ≠ 0)
    (hsum : ζ + ζ ^ d = ⟨y, 0⟩) (hk : ζ ^ k = -1) (hm : ζ ^ m = 1)
    (hcases : q % m = 1 ∨ q % m = d ∨ q % m = k + 1 ∨ q % m = (k + d) % m)
    (hd1 : d * (k + 1) % m = (k + d) % m) (hd2 : d * ((k + d) % m) % m = k + 1) :
    q % m = 1 ∨ q % m = d := by
  have : Fact q.Prime := ⟨hq⟩
  have hneg : ζ ^ (k + 1) + ζ ^ ((k + d) % m) = -⟨y, 0⟩ := by
    rw [← quadAlg_pow_mod hm (k + d), pow_succ, pow_add, ← mul_add, hk, hsum, neg_one_mul]
  have hfrob := quadAlg_frob_sum hq ζ y hsum
  rw [quadAlg_pow_mod hm q, quadAlg_pow_mod hm (d * q)] at hfrob
  rcases hcases with h1 | hd | h3 | h4
  · exact Or.inl h1
  · exact Or.inr hd
  · exfalso
    rw [Nat.mul_mod, h3, Nat.mod_mul_mod, hd1, hneg] at hfrob
    have hre : -y = y := congrArg QuadraticAlgebra.re hfrob
    exact mul_ne_zero h2ne hy (by linear_combination -hre)
  · exfalso
    rw [Nat.mul_mod, h4, Nat.mod_mul_mod, hd2, add_comm, hneg] at hfrob
    have hre : -y = y := congrArg QuadraticAlgebra.re hfrob
    exact mul_ne_zero h2ne hy (by linear_combination -hre)

private theorem prime_mod_three_of_sq_neg_three {q : ℕ} (hq : q.Prime) (hq3 : 3 < q) {x : ZMod q}
    (hx : x ^ 2 = -3) : q % 3 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 := zmod_natCast_ne_zero_of_lt (a := 2) (by decide) (by omega)
  have h3ne : (3 : ZMod q) ≠ 0 := zmod_natCast_ne_zero_of_lt (by decide) hq3
  let ω : ZMod q := (x - 1) * (2 : ZMod q)⁻¹
  have h2ω : 2 * ω = x - 1 := by
    dsimp only [ω]
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
  have hquad : ω ^ 2 + ω + 1 = 0 := by
    have h4 : (4 : ZMod q) ≠ 0 := by
      rw [show (4 : ZMod q) = 2 * 2 by ring]; exact mul_ne_zero h2ne h2ne
    apply mul_left_cancel₀ h4
    rw [mul_zero]
    calc (4 : ZMod q) * (ω ^ 2 + ω + 1) = (2 * ω) ^ 2 + 2 * (2 * ω) + 4 := by ring
      _ = (x - 1) ^ 2 + 2 * (x - 1) + 4 := by rw [h2ω]
      _ = x ^ 2 + 3 := by ring
      _ = 0 := by rw [hx]; ring
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hquad
  have hne1 : ω ≠ 1 := fun h1 => by rw [h1] at hquad; exact h3ne (by linear_combination hquad)
  have hne0 : ω ≠ 0 := fun h0 => by rw [h0, zero_pow (by decide)] at h3; exact zero_ne_one h3
  have hdvd3 : 3 ∣ q - 1 :=
    orderOf_dvd_sub_one_of_pow hq hne0 (by decide) h3 fun d hd0 hd3 hdvd hwd => by
    have hd1 : d = 1 := by
      have : d ≠ 2 := fun h2 => by rw [h2] at hdvd; exact absurd hdvd (by decide)
      omega
    subst hd1; rw [pow_one] at hwd; exact hne1 hwd
  omega

private theorem prime_mod_eight_of_sq_two {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) {x : ZMod q}
    (hx : x ^ 2 = 2) : q % 8 = 1 ∨ q % 8 = 7 := by
  have : Fact q.Prime := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 :=
    zmod_natCast_ne_zero_of_lt (by decide) (lt_of_le_of_ne hq.two_le hq2.symm)
  have hxne : x ≠ 0 := fun h0 => by rw [h0, zero_pow (by decide)] at hx; exact h2ne hx.symm
  let c : ZMod q := x * (2 : ZMod q)⁻¹
  have hc2 : 2 * c = x := by dsimp only [c]; rw [mul_comm, mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
  have hcsq : 2 * c ^ 2 = 1 := by
    apply mul_left_cancel₀ h2ne
    calc 2 * (2 * c ^ 2) = (2 * c) ^ 2 := by ring
      _ = x ^ 2 := by rw [hc2]
      _ = 2 * 1 := by rw [hx, mul_one]
  let ζ : QuadraticAlgebra (ZMod q) (-1) 0 := ⟨c, c⟩
  have hζ2 : ζ ^ 2 = ⟨0, 1⟩ := by
    rw [sq]; ext
    · simp only [ζ, QuadraticAlgebra.re_mul]; ring
    · simp only [ζ, QuadraticAlgebra.im_mul]; linear_combination hcsq
  obtain ⟨hζ4, hζ8⟩ := quadAlg_pow_i hζ2
  have hsum : ζ + ζ ^ 7 = ⟨x, 0⟩ := by
    have hζ7 : ζ ^ 7 = ⟨c, -c⟩ := by
      rw [show ζ ^ 7 = ζ ^ 4 * ζ ^ 2 * ζ by ring, hζ4, hζ2]
      ext <;> simp only [ζ, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_one,
        QuadraticAlgebra.im_one] <;> ring
    rw [hζ7]; ext
    · simp only [ζ, QuadraticAlgebra.re_add]; linear_combination hc2
    · simp only [ζ, QuadraticAlgebra.im_add]; ring
  have hqodd : q % 2 = 1 := by have := hq.eq_two_or_odd; omega
  exact quadAlg_frob_or_eq hq h2ne hxne hsum hζ4 hζ8 (by omega) (by decide) (by decide)

private theorem prime_mod_eight_of_sq_neg_two {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) {x : ZMod q}
    (hx : x ^ 2 = -2) : q % 8 = 1 ∨ q % 8 = 3 := by
  have : Fact q.Prime := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 :=
    zmod_natCast_ne_zero_of_lt (by decide) (lt_of_le_of_ne hq.two_le hq2.symm)
  have hxne : x ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by decide)] at hx; exact h2ne (neg_eq_zero.mp hx.symm)
  let c : ZMod q := x * (2 : ZMod q)⁻¹
  have hc2 : 2 * c = x := by dsimp only [c]; rw [mul_comm, mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
  have hcsq : 2 * c ^ 2 = -1 := by
    apply mul_left_cancel₀ h2ne
    calc 2 * (2 * c ^ 2) = (2 * c) ^ 2 := by ring
      _ = x ^ 2 := by rw [hc2]
      _ = 2 * (-1) := by rw [hx]; ring
  let ζ : QuadraticAlgebra (ZMod q) (-1) 0 := ⟨-c, c⟩
  have hζ2 : ζ ^ 2 = ⟨0, 1⟩ := by
    rw [sq]; ext
    · simp only [ζ, QuadraticAlgebra.re_mul]; ring
    · simp only [ζ, QuadraticAlgebra.im_mul]; linear_combination -hcsq
  obtain ⟨hζ4, hζ8⟩ := quadAlg_pow_i hζ2
  have hsum : ζ + ζ ^ 3 = ⟨-x, 0⟩ := by
    have hζ3 : ζ ^ 3 = ⟨-c, -c⟩ := by
      rw [show ζ ^ 3 = ζ ^ 2 * ζ by ring, hζ2]
      ext <;> simp only [ζ, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring
    rw [hζ3]; ext
    · simp only [ζ, QuadraticAlgebra.re_add]; linear_combination -hc2
    · simp only [ζ, QuadraticAlgebra.im_add]; ring
  have hqodd : q % 2 = 1 := by have := hq.eq_two_or_odd; omega
  exact quadAlg_frob_or_eq hq h2ne (neg_ne_zero.mpr hxne) hsum hζ4 hζ8 (by omega)
    (by decide) (by decide)

private theorem prime_mod_twelve_of_sq_three {q : ℕ} (hq : q.Prime) (hq3 : 3 < q) {x : ZMod q}
    (hx : x ^ 2 = 3) : q % 12 = 1 ∨ q % 12 = 11 := by
  have : Fact q.Prime := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 := zmod_natCast_ne_zero_of_lt (a := 2) (by decide) (by omega)
  have h3ne : (3 : ZMod q) ≠ 0 := zmod_natCast_ne_zero_of_lt (by decide) hq3
  have hxne : x ≠ 0 := fun h0 => by rw [h0, zero_pow (by decide)] at hx; exact h3ne hx.symm
  let c : ZMod q := x * (2 : ZMod q)⁻¹
  let h : ZMod q := (2 : ZMod q)⁻¹
  have hc2 : 2 * c = x := by dsimp only [c]; rw [mul_comm, mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
  have hh2 : 2 * h = 1 := mul_inv_cancel₀ h2ne
  have h4ne : (4 : ZMod q) ≠ 0 := by
    rw [show (4 : ZMod q) = 2 * 2 by ring]; exact mul_ne_zero h2ne h2ne
  have hsq : c ^ 2 + h ^ 2 = 1 := by
    apply mul_left_cancel₀ h4ne
    calc 4 * (c ^ 2 + h ^ 2) = (2 * c) ^ 2 + (2 * h) ^ 2 := by ring
      _ = x ^ 2 + 1 ^ 2 := by rw [hc2, hh2]
      _ = 4 * 1 := by rw [hx]; ring
  have hdiff : c ^ 2 - h ^ 2 = h := by
    apply mul_left_cancel₀ h4ne
    calc 4 * (c ^ 2 - h ^ 2) = (2 * c) ^ 2 - (2 * h) ^ 2 := by ring
      _ = x ^ 2 - 1 ^ 2 := by rw [hc2, hh2]
      _ = 2 * (2 * h) := by rw [hx, hh2]; ring
      _ = 4 * h := by ring
  let η : QuadraticAlgebra (ZMod q) (-1) 0 := ⟨c, h⟩
  have hη2 : η ^ 2 = ⟨h, c⟩ := by
    rw [sq]; ext
    · simp only [η, QuadraticAlgebra.re_mul]; linear_combination hdiff
    · simp only [η, QuadraticAlgebra.im_mul]; linear_combination c * hh2
  have hη3 : η ^ 3 = ⟨0, 1⟩ := by
    rw [show η ^ 3 = η ^ 2 * η by ring, hη2]; ext
    · simp only [η, QuadraticAlgebra.re_mul]; ring
    · simp only [η, QuadraticAlgebra.im_mul]; linear_combination hsq
  obtain ⟨hη6, hη12⟩ := quadAlg_pow_i hη3
  have hsum : η + η ^ 11 = ⟨x, 0⟩ := by
    have hη11 : η ^ 11 = ⟨c, -h⟩ := by
      rw [show η ^ 11 = η ^ 6 * η ^ 3 * η ^ 2 by ring, hη6, hη3, hη2]
      ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_one,
        QuadraticAlgebra.im_one] <;> ring
    rw [hη11]; ext
    · simp only [η, QuadraticAlgebra.re_add]; linear_combination hc2
    · simp only [η, QuadraticAlgebra.im_add]; ring
  have hq2 : q % 2 = 1 := by have := hq.eq_two_or_odd; omega
  have hq3' : q % 3 ≠ 0 := prime_mod_ne_zero_of_ne hq Nat.prime_three (by omega)
  have hcases : q % 12 = 1 ∨ q % 12 = 11 ∨ q % 12 = 7 ∨ q % 12 = 5 := by
    clear c h hc2 hh2 h4ne hsq hdiff η hη2 hη3 hη6 hη12 hsum hx hxne h2ne h3ne
    omega
  exact quadAlg_frob_or_eq hq h2ne hxne hsum hη6 hη12 hcases (by decide) (by decide)

private theorem exists_prime_dvd_mod_ne_one {M m : ℕ} (hm : 2 ≤ m) (hM : 1 ≤ M) (hmod : M % m ≠ 1)
    (hcop : Nat.Coprime M m) : ∃ p : ℕ, p.Prime ∧ p ∣ M ∧ p % m ≠ 1 := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    have hne1 : M ≠ 1 := fun h1 => by subst h1; exact hmod (Nat.mod_eq_of_lt hm)
    set p := M.minFac
    have hp : p.Prime := Nat.minFac_prime hne1
    have hpdvd : p ∣ M := Nat.minFac_dvd M
    by_cases hp1 : p % m = 1
    · obtain ⟨k, hk⟩ := hpdvd
      have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hk; omega
      have hk_lt : k < M := hk ▸ lt_mul_of_one_lt_left hk_pos hp.one_lt
      have hk_cop : Nat.Coprime k m := (Nat.coprime_mul_iff_left.mp (hk ▸ hcop)).right
      have hk_mod : k % m ≠ 1 := fun hk1 =>
        hmod (by rw [hk, Nat.mul_mod, hp1, hk1, mul_one, Nat.mod_eq_of_lt hm])
      obtain ⟨q, hq, hqdvd, hqmod⟩ := ih k hk_lt hk_pos hk_mod hk_cop
      exact ⟨q, hq, hqdvd.trans ⟨p, by rw [hk, mul_comm]⟩, hqmod⟩
    · exact ⟨p, hp, hpdvd, hp1⟩

private theorem exists_prime_gt_mod_linear {m N : ℕ} (hm : 2 ≤ m) (hM_mod : (m - 1) % m ≠ 1) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p % m ≠ 1 ∧ Nat.Coprime p m := by
  set F := (max N m).factorial
  have hF_pos : 1 ≤ F := Nat.factorial_pos _
  set M := m * F - 1
  have h2le : 2 ≤ m * F := le_trans hm (Nat.le_mul_of_pos_right m hF_pos)
  have hM_mod' : M % m = m - 1 := by
    have h1 : M = m * (F - 1) + (m - 1) := by
      have : m * F = m * (F - 1) + m := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hF_pos]
      omega
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hM_cop : Nat.Coprime M m := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd4 : Nat.gcd M m ∣ 1 := by
      rw [show 1 = m * F - M by omega]
      exact Nat.dvd_sub (dvd_mul_of_dvd_left (Nat.gcd_dvd_right M m) F) (Nat.gcd_dvd_left M m)
    exact Nat.le_antisymm (Nat.le_of_dvd (by decide) hd4)
      (Nat.gcd_pos_of_pos_right M (by omega))
  obtain ⟨p, hp, hpdvd, hpmod⟩ := exists_prime_dvd_mod_ne_one hm (by omega)
    (by rw [hM_mod']; exact fun h1 => hM_mod (by rw [Nat.mod_eq_of_lt (by omega), h1])) hM_cop
  have hp_gt : N < p := by
    by_contra hle
    have hpF : p ∣ F := (Nat.Prime.dvd_factorial hp).mpr (by omega)
    exact hp.not_dvd_one (by
      rw [show 1 = m * F - M by omega]
      exact Nat.dvd_sub (dvd_mul_of_dvd_right hpF m) hpdvd)
  exact ⟨p, hp, hp_gt, hpmod, hM_cop.coprime_dvd_left hpdvd⟩

private theorem not_dvd_prod_primes_Icc {p lo hi : ℕ} (hp : p.Prime) (hlt : p < lo) :
    ¬ p ∣ ∏ q ∈ (Finset.Icc lo hi).filter Nat.Prime, q := by
  intro hd
  obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd hd
  have hq' := Finset.mem_filter.mp hq
  have hqI := Finset.mem_Icc.mp hq'.left
  have := (Nat.prime_dvd_prime_iff_eq hp hq'.right).mp hpq
  omega

private theorem exists_prime_gt_of_four_mul_sq_sub_one {a k : ℕ} (ha : 2 ≤ a)
    (hdich : ∀ {p : ℕ}, p.Prime → k < p → ∀ {x : ZMod p}, x ^ 2 = (a : ZMod p) →
      p % (4 * a) = 1 ∨ p % (4 * a) = 4 * a - 1) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ 4 * a - 1 [MOD 4 * a] := by
  set F := (max N k).factorial
  have hF_pos : 1 ≤ F := Nat.factorial_pos _
  have hsq : 1 ≤ F ^ 2 := Nat.one_le_pow 2 F hF_pos
  have h4a_le : 4 * a ≤ 4 * a * F ^ 2 := Nat.le_mul_of_pos_right _ hsq
  set M := 4 * a * F ^ 2 - 1
  have hM_mod : M % (4 * a) = 4 * a - 1 := by
    have h1 : M = 4 * a * (F ^ 2 - 1) + (4 * a - 1) := by
      have : 4 * a * F ^ 2 = 4 * a * (F ^ 2 - 1) + 4 * a := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hsq]
      omega
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hM_cop : Nat.Coprime M (4 * a) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd M (4 * a) ∣ 1 := by
      rw [show 1 = 4 * a * F ^ 2 - M by omega]
      exact Nat.dvd_sub (dvd_mul_of_dvd_left (Nat.gcd_dvd_right M (4 * a)) (F ^ 2))
        (Nat.gcd_dvd_left M (4 * a))
    exact Nat.le_antisymm (Nat.le_of_dvd (by decide) hd1)
      (Nat.gcd_pos_of_pos_right M (by omega))
  obtain ⟨p, hp, hpd, hpmod⟩ := exists_prime_dvd_mod_ne_one (by omega : 2 ≤ 4 * a) (by omega)
    (by omega) hM_cop
  have hp_gt : max N k < p := by
    by_contra hle
    have hpF : p ∣ F := (Nat.Prime.dvd_factorial hp).mpr (by omega)
    have hpm : p ∣ 4 * a * F ^ 2 := dvd_mul_of_dvd_right (dvd_pow hpF (by decide)) (4 * a)
    exact hp.not_dvd_one (by rw [show 1 = 4 * a * F ^ 2 - M by omega]; exact Nat.dvd_sub hpm hpd)
  have hx : ((2 * a * F : ℕ) : ZMod p) ^ 2 = (a : ZMod p) := by
    have h0 : ((M : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff M p).mpr hpd
    have hcast : ((M : ℕ) : ZMod p) = 4 * (a : ZMod p) * (F : ZMod p) ^ 2 - 1 := by
      simp only [M, Nat.cast_sub (by omega : 1 ≤ 4 * a * F ^ 2), Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat, Nat.cast_one]
    rw [hcast] at h0
    push_cast
    linear_combination (a : ZMod p) * h0
  rcases hdich hp (lt_of_le_of_lt (le_max_right N k) hp_gt) hx with h1 | hlast
  · exact absurd h1 hpmod
  · exact ⟨p, hp, lt_of_le_of_lt (le_max_left N k) hp_gt,
      by rw [Nat.ModEq, hlast, Nat.mod_eq_of_lt (by omega)]⟩

private theorem exists_prime_gt_mod_eight_classes (N : ℕ) :
    (∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ 3 [MOD 8]) ∧
      (∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ 5 [MOD 8]) ∧
      (∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ 7 [MOD 8]) := by
  set K := max N 3
  set Podd := ∏ q ∈ (Finset.Icc 3 K).filter Nat.Prime, q
  have hPodd_odd : Podd % 2 = 1 := by
    have hnot2 : ¬ 2 ∣ Podd := not_dvd_prod_primes_Icc Nat.prime_two (by decide)
    omega
  have hPodd_sq : Podd ^ 2 % 8 = 1 := by
    have h1 : Podd % 8 = 1 ∨ Podd % 8 = 3 ∨ Podd % 8 = 5 ∨ Podd % 8 = 7 := by omega
    rcases h1 with h | h | h | h <;> rw [sq, Nat.mul_mod, h]
  have hgt_of_dvd : ∀ {M : ℕ} (c : ℕ), c = 2 ∨ c = 4 → M = Podd ^ 2 + c →
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ M → N < p := by
    intro M c hc hM p hp hp2 hpd
    by_contra hle
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hpP : p ∣ Podd :=
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, by omega⟩, hp⟩)
    have hpc : p ∣ c := by
      rw [show c = M - Podd ^ 2 by omega]; exact Nat.dvd_sub hpd (dvd_pow hpP (by decide))
    rcases hc with rfl | rfl
    · have := Nat.le_of_dvd (by decide) hpc; omega
    · have h2p : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hpc)
      have := Nat.le_of_dvd (by decide) h2p; omega
  have hPodd_pick : ∀ (c : ℕ), c = 2 ∨ c = 4 →
      ∃ p : ℕ, p.Prime ∧ N < p ∧ p ≠ 2 ∧ p % 8 ≠ 1 ∧ ((Podd : ZMod p)) ^ 2 = -(c : ZMod p) := by
    intro c hc
    set M := Podd ^ 2 + c
    have hM_cop : Nat.Coprime M 8 :=
      Nat.Coprime.pow_right 3 (Nat.prime_two.coprime_iff_not_dvd.mpr
        (by rcases hc with rfl | rfl <;> omega)).symm
    obtain ⟨p, hp, hpd, hpmod⟩ := exists_prime_dvd_mod_ne_one (by decide : 2 ≤ 8)
      (by rcases hc with rfl | rfl <;> omega) (by rcases hc with rfl | rfl <;> omega) hM_cop
    have hp2 : p ≠ 2 := fun h2 => by subst h2; rcases hc with rfl | rfl <;> omega
    have hx : ((Podd : ZMod p)) ^ 2 = -(c : ZMod p) := by
      have h0 : ((M : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff M p).mpr hpd
      simp only [M, Nat.cast_add, Nat.cast_pow] at h0
      linear_combination h0
    exact ⟨p, hp, hgt_of_dvd c hc rfl p hp hp2 hpd, hp2, hpmod, hx⟩
  refine ⟨?_, ?_, ?_⟩
  · -- 3 [MOD 8] via Podd ^ 2 + 2
    obtain ⟨p, hp, hgt, hp2, hpmod, hx⟩ := hPodd_pick 2 (Or.inl rfl)
    rcases prime_mod_eight_of_sq_neg_two hp hp2 (by simpa only [Nat.cast_ofNat] using hx)
      with h1 | h3
    · exact absurd h1 hpmod
    · exact ⟨p, hp, hgt, by rw [Nat.ModEq, h3]⟩
  · -- 5 [MOD 8] via Podd ^ 2 + 4
    obtain ⟨p, hp, hgt, hp2, hpmod, hx⟩ := hPodd_pick 4 (Or.inr rfl)
    have : Fact p.Prime := ⟨hp⟩
    have h2ne : (2 : ZMod p) ≠ 0 :=
      zmod_natCast_ne_zero_of_lt (by decide) (lt_of_le_of_ne hp.two_le hp2.symm)
    have hx1 : ((Podd : ZMod p) * (2 : ZMod p)⁻¹) ^ 2 = -1 := by
      have h4ne : (4 : ZMod p) ≠ 0 := by
        rw [show (4 : ZMod p) = 2 * 2 by ring]; exact mul_ne_zero h2ne h2ne
      apply mul_left_cancel₀ h4ne
      calc 4 * ((Podd : ZMod p) * (2 : ZMod p)⁻¹) ^ 2
          = (Podd : ZMod p) ^ 2 * (2 * (2 : ZMod p)⁻¹) ^ 2 := by ring
        _ = (Podd : ZMod p) ^ 2 := by rw [mul_inv_cancel₀ h2ne, one_pow, mul_one]
        _ = 4 * (-1) := by rw [mul_neg_one]; simpa only [Nat.cast_ofNat] using hx
    have hp4ne3 : p % 4 ≠ 3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one hx1
    have hpodd : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
    have hp5 : p % 8 = 5 := by
      clear K Podd hPodd_odd hPodd_sq hgt_of_dvd hPodd_pick hx hx1 h2ne; omega
    exact ⟨p, hp, hgt, by rw [Nat.ModEq, hp5]⟩
  · -- 7 [MOD 8] via 8 * F^2 - 1
    exact exists_prime_gt_of_four_mul_sq_sub_one (a := 2) (k := 3) le_rfl
      (fun {_} hp hp3 {_} hx => prime_mod_eight_of_sq_two hp (by omega)
        (by simpa only [Nat.cast_ofNat] using hx)) N

private theorem exists_prime_gt_mod_twelve_classes (N : ℕ) :
    (∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ 5 [MOD 12]) ∧
      (∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ 7 [MOD 12]) ∧
      (∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ 11 [MOD 12]) := by
  set K := max N 5
  set P5 := ∏ q ∈ (Finset.Icc 5 K).filter Nat.Prime, q
  have hP5_not2 : ¬ 2 ∣ P5 := not_dvd_prod_primes_Icc Nat.prime_two (by decide)
  have hP5_not3 : ¬ 3 ∣ P5 := not_dvd_prod_primes_Icc Nat.prime_three (by decide)
  have hP5_sq : P5 ^ 2 % 12 = 1 := by
    have h1 : P5 % 12 = 1 ∨ P5 % 12 = 5 ∨ P5 % 12 = 7 ∨ P5 % 12 = 11 := by omega
    rcases h1 with h | h | h | h <;> rw [sq, Nat.mul_mod, h]
  have hcop12 : ∀ M : ℕ, ¬ 2 ∣ M → ¬ 3 ∣ M → Nat.Coprime M 12 := fun M h2 h3 =>
    Nat.Coprime.mul_right (Nat.Coprime.pow_right 2 (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm)
      (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
  have hgt_P5 : ∀ {M : ℕ} (c : ℕ), c = 1 ∨ c = 3 → M = 4 * P5 ^ 2 + c →
      ∀ p : ℕ, p.Prime → 3 < p → p ∣ M → N < p := by
    intro M c hc hM p hp hp3 hpd
    by_contra hle
    have hp5 : 5 ≤ p := by
      have : p ≠ 4 := fun h4 => (by decide : ¬ Nat.Prime 4) (h4 ▸ hp)
      omega
    have hpP : p ∣ P5 :=
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp5, by omega⟩, hp⟩)
    have hpc : p ∣ c := by
      rw [show c = M - 4 * P5 ^ 2 by omega]
      exact Nat.dvd_sub hpd (dvd_mul_of_dvd_right (dvd_pow hpP (by decide)) 4)
    rcases hc with rfl | rfl
    · exact hp.not_dvd_one hpc
    · have := Nat.le_of_dvd (by decide) hpc; omega
  have hP5_pick : ∀ (c : ℕ), c = 1 ∨ c = 3 →
      ∃ p : ℕ, p.Prime ∧ N < p ∧ 3 < p ∧ p % 12 ≠ 1 ∧
        ((2 * P5 : ℕ) : ZMod p) ^ 2 = -(c : ZMod p) := by
    intro c hc
    set M := 4 * P5 ^ 2 + c
    have hM_mod : M % 12 = 4 + c := by
      rw [Nat.add_mod, Nat.mul_mod, hP5_sq]
      rcases hc with rfl | rfl <;> decide
    obtain ⟨p, hp, hpd, hpmod⟩ :=
      exists_prime_dvd_mod_ne_one (by decide : 2 ≤ 12) (by omega)
        (by rcases hc with rfl | rfl <;> omega)
        (hcop12 M (by rcases hc with rfl | rfl <;> omega) (by rcases hc with rfl | rfl <;> omega))
    have hp3 : 3 < p := by
      have hne2 : p ≠ 2 := fun h2 => by subst h2; rcases hc with rfl | rfl <;> omega
      have hne3 : p ≠ 3 := fun h3 => by subst h3; rcases hc with rfl | rfl <;> omega
      have := hp.two_le; omega
    have hx : ((2 * P5 : ℕ) : ZMod p) ^ 2 = -(c : ZMod p) := by
      have h0 : ((M : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff M p).mpr hpd
      simp only [M, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h0
      push_cast; linear_combination h0
    exact ⟨p, hp, hgt_P5 c hc rfl p hp hp3 hpd, hp3, hpmod, hx⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨p, hp, hgt, hp3, hpmod, hx⟩ := hP5_pick 1 (Or.inl rfl)
    have : Fact p.Prime := ⟨hp⟩
    have hp4ne3 : p % 4 ≠ 3 :=
      ZMod.mod_four_ne_three_of_sq_eq_neg_one (by simpa only [Nat.cast_one] using hx)
    have hpodd : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
    have hpm3 : p % 3 ≠ 0 := prime_mod_ne_zero_of_ne hp Nat.prime_three (by omega)
    have hp5 : p % 12 = 5 := by clear K P5 hP5_not2 hP5_not3 hP5_sq hcop12 hgt_P5 hP5_pick hx; omega
    exact ⟨p, hp, hgt, by rw [Nat.ModEq, hp5]⟩
  · obtain ⟨p, hp, hgt, hp3, hpmod, hx⟩ := hP5_pick 3 (Or.inr rfl)
    have hpm3 := prime_mod_three_of_sq_neg_three hp hp3 (by simpa only [Nat.cast_ofNat] using hx)
    have hpm2 : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
    have hp7 : p % 12 = 7 := by clear K P5 hP5_not2 hP5_not3 hP5_sq hcop12 hgt_P5 hP5_pick hx; omega
    exact ⟨p, hp, hgt, by rw [Nat.ModEq, hp7]⟩
  · -- 11 [MOD 12] via 12 * F^2 - 1
    exact exists_prime_gt_of_four_mul_sq_sub_one (a := 3) (k := 5) (by decide)
      (fun {_} hp hp5 {_} hx => prime_mod_twelve_of_sq_three hp (by omega)
        (by simpa only [Nat.cast_ofNat] using hx)) N

/-- Elementary infinitude of primes in the six progressions `3 [MOD 4]`, `2 [MOD 3]`, `5 [MOD 6]`,
`3 [MOD 8]`, `5 [MOD 8]`, and `7 [MOD 8]` (zero `Real`, zero `Complex`). -/
theorem exists_prime_gt_quadratic_progressions (N : ℕ) :
    (∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ 3 [MOD 4]) ∧
      (∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ 2 [MOD 3]) ∧
      (∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ 5 [MOD 6]) ∧
      (∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ 3 [MOD 8]) ∧
      (∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ 5 [MOD 8]) ∧
      (∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ 7 [MOD 8]) := by
  obtain ⟨h83, h85, h87⟩ := exists_prime_gt_mod_eight_classes N
  refine ⟨?_, ?_, ?_, h83, h85, h87⟩
  · obtain ⟨p, hp, hgt, hmod, hcop⟩ :=
      exists_prime_gt_mod_linear (m := 4) (N := N) (by decide) (by decide)
    have hp2 : p % 2 ≠ 0 :=
      mt Nat.dvd_of_mod_eq_zero (not_dvd_of_coprime_dvd hcop (by decide) (by decide))
    exact ⟨p, hp, hgt, by rw [Nat.ModEq]; omega⟩
  · obtain ⟨p, hp, hgt, hmod, hcop⟩ :=
      exists_prime_gt_mod_linear (m := 3) (N := N) (by decide) (by decide)
    have hp3 : p % 3 ≠ 0 :=
      mt Nat.dvd_of_mod_eq_zero (not_dvd_of_coprime_dvd hcop dvd_rfl (by decide))
    exact ⟨p, hp, hgt, by rw [Nat.ModEq]; omega⟩
  · obtain ⟨p, hp, hgt, hmod, hcop⟩ :=
      exists_prime_gt_mod_linear (m := 6) (N := N) (by decide) (by decide)
    have hp2 : p % 2 ≠ 0 :=
      mt Nat.dvd_of_mod_eq_zero (not_dvd_of_coprime_dvd hcop (by decide) (by decide))
    have hp3 : p % 3 ≠ 0 :=
      mt Nat.dvd_of_mod_eq_zero (not_dvd_of_coprime_dvd hcop (by decide) (by decide))
    exact ⟨p, hp, hgt, by rw [Nat.ModEq]; omega⟩

/-- Complete elementary Dirichlet theorem for every small modulus `m ∈ {1, 2, 3, 4, 6, 8, 12}` and
every coprime residue `a` (`Nat.Coprime a m`), proved with zero `Real`, zero `Complex`, and zero
`L`-functions (reusing `ZsigmondyAndWolstenholme.exists_prime_ge_and_modEq_one` for
`a ≡ 1 [MOD m]`). -/
theorem dirichlet_small_moduli {m a : ℕ}
    (hm : m ∈ ({1, 2, 3, 4, 6, 8, 12} : Finset ℕ)) (hcop : Nat.Coprime a m) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ a [MOD m] := by
  have hmod1 : ∀ {k : ℕ}, 1 ≤ k → ∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ 1 [MOD k] := by
    intro k hk
    obtain ⟨p, hge, hp, hmod⟩ :=
      Cslib.NumberTheory.ZsigmondyAndWolstenholme.exists_prime_ge_and_modEq_one hk (N + 1)
    exact ⟨p, hp, by omega, hmod⟩
  have hlift : ∀ {k r : ℕ}, a % k = r → (∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ r [MOD k]) →
      ∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ a [MOD k] := by
    rintro k r ha ⟨p, hp, hgt, hmod⟩
    exact ⟨p, hp, hgt, by rw [Nat.ModEq] at hmod ⊢; rw [hmod, ← ha, Nat.mod_mod]⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  by_cases hm1 : m = 1
  · subst hm1
    obtain ⟨p, hp, hgt, _⟩ := hmod1 (k := 1) le_rfl
    exact ⟨p, hp, hgt, Nat.modEq_one⟩
  · have hm_pos : 1 ≤ m := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    by_cases ha1 : a % m = 1
    · exact hlift ha1 (hmod1 hm_pos)
    · have hndvd : ∀ d : ℕ, d ∣ m → 1 < d → a % d ≠ 0 := fun d hd hd1 =>
        mt Nat.dvd_of_mod_eq_zero (not_dvd_of_coprime_dvd hcop hd hd1)
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hm1
      · have := hndvd 2 dvd_rfl (by decide); clear hmod1 hlift hcop hm1 hm_pos hndvd; omega
      · have := hndvd 3 dvd_rfl (by decide)
        have ha : a % 3 = 2 := by clear hmod1 hlift hcop hm1 hm_pos hndvd; omega
        exact hlift ha (exists_prime_gt_quadratic_progressions N).2.1
      · have := hndvd 2 (by decide) (by decide)
        have ha : a % 4 = 3 := by clear hmod1 hlift hcop hm1 hm_pos hndvd; omega
        exact hlift ha (exists_prime_gt_quadratic_progressions N).1
      · have := hndvd 2 (by decide) (by decide); have := hndvd 3 (by decide) (by decide)
        have ha : a % 6 = 5 := by clear hmod1 hlift hcop hm1 hm_pos hndvd; omega
        exact hlift ha (exists_prime_gt_quadratic_progressions N).2.2.1
      · have := hndvd 2 (by decide) (by decide)
        have hcases : a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by
          clear hmod1 hlift hcop hm1 hm_pos hndvd; omega
        obtain ⟨_, _, _, h83, h85, h87⟩ := exists_prime_gt_quadratic_progressions N
        rcases hcases with h | h | h
        · exact hlift h h83
        · exact hlift h h85
        · exact hlift h h87
      · have := hndvd 2 (by decide) (by decide); have := hndvd 3 (by decide) (by decide)
        have hcases : a % 12 = 5 ∨ a % 12 = 7 ∨ a % 12 = 11 := by
          clear hmod1 hlift hcop hm1 hm_pos hndvd; omega
        obtain ⟨h125, h127, h1211⟩ := exists_prime_gt_mod_twelve_classes N
        rcases hcases with h | h | h
        · exact hlift h h125
        · exact hlift h h127
        · exact hlift h h1211

end Cslib.NumberTheory.SylvesterSchurAndKummer
