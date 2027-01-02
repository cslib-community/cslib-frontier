/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Digit sums in arbitrary base

## Main results

* `Nat.sum_digits_eq_mod_add_div` splits off the least significant digit in any base.
* `Nat.sum_digits_mul_pow` removes trailing zero digits.
* `Nat.sum_digits_pow` evaluates the digit sum of a power of the base.
* `Cslib.ForMathlib.Nat.sum_digits_add_mul_pow` splits off a block of low digits.
* `Cslib.ForMathlib.Nat.digits_pow_sub_one` and
  `Cslib.ForMathlib.Nat.sum_digits_pow_sub_one` evaluate the digits of `p ^ n - 1`.
* `Nat.sum_digits_sum_le` bounds the digit sum of a sum by the sum of the
  individual digit sums.
* `Cslib.ForMathlib.Nat.sum_digits_add_le` is the case of two summands.
* `Cslib.ForMathlib.Nat.sum_digits_mod_pow_sub_one_le`: reduction modulo `p ^ n - 1` does not
  increase the digit sum.
* `Cslib.ForMathlib.Nat.sum_digits_pow_sub_one_sub_add`: the digit sum of the complement.
* `Cslib.ForMathlib.Nat.succ_mul_pow_le_of_le_sum_digits`,
  `Cslib.ForMathlib.Nat.add_mul_pow_le_of_sum_digits_le`: the least and the largest numbers with a
  bound on the digit sum.
* `Cslib.ForMathlib.Nat.sum_digits_pow_sub_mul_pow`: the second bound is attained.
* `Cslib.ForMathlib.Nat.sum_range_digit_add_le`: carries only decrease sums of low digits.

## References

* [V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*][GuruswamiRudraSudan2025]
-/

public section

namespace Nat

open Finset

variable {p : ℕ}

/-- Splitting off the least significant digit decomposes the digit sum in any base. -/
theorem sum_digits_eq_mod_add_div (p x : ℕ) :
    (digits p x).sum = x % p + (digits p (x / p)).sum := by
  match p with
  | 0 => cases x <;> simp
  | 1 => simp [Nat.mod_one]
  | p + 2 =>
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [digits_def (by omega) (pos_of_ne_zero hx), List.sum_cons]

/-- Multiplying by a power of the base does not affect the digit sum. -/
theorem sum_digits_mul_pow (hp : 0 < p) (x j : ℕ) :
    (digits p (x * p ^ j)).sum = (digits p x).sum := by
  rcases (Nat.succ_le_of_lt hp).eq_or_lt with rfl | hp
  · simp
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [mul_comm, digits_base_pow_mul hp (pos_of_ne_zero hx)]
  simp

/-- A power of a positive base has digit sum one. -/
theorem sum_digits_pow (hp : 0 < p) (n : ℕ) : (digits p (p ^ n)).sum = 1 := by
  rcases (Nat.succ_le_of_lt hp).eq_or_lt with rfl | hp'
  · simp
  simpa [digits_of_lt p 1 one_ne_zero hp'] using sum_digits_mul_pow hp 1 n

/-- Carrying in a sum can only decrease the digit sum, in any base. -/
theorem sum_digits_sum_le {ι : Type*} (p : ℕ) (S : Finset ι) (f : ι → ℕ) :
    (digits p (∑ i ∈ S, f i)).sum ≤ ∑ i ∈ S, (digits p (f i)).sum := by
  match p with
  | 0 =>
    have h0 (x : ℕ) : (digits 0 x).sum = x := by cases x <;> simp
    simp [h0]
  | 1 => simp
  | p + 2 =>
    set b := p + 2
    have hb : 1 < b := by omega
    let M := Nat.log b (∑ i ∈ S, f i) + 1
    have hdiv (k : ℕ) : ∑ i ∈ S, f i / b ^ (k + 1) ≤ (∑ i ∈ S, f i) / b ^ (k + 1) := by
      rw [Nat.le_div_iff_mul_le (pow_pos (by omega) _), sum_mul]
      exact sum_le_sum fun i _ => Nat.div_mul_le_self _ _
    have hsum : ∑ i ∈ S, ∑ k ∈ range (Nat.log b (f i) + 1), f i / b ^ (k + 1) ≤
        ∑ k ∈ range M, (∑ i ∈ S, f i) / b ^ (k + 1) := by
      calc
        _ = ∑ i ∈ S, ∑ k ∈ range M, f i / b ^ (k + 1) := by
          refine sum_congr rfl fun i hi => sum_subset (range_mono ?_) fun k _ hk => ?_
          · exact Nat.succ_le_succ
              (Nat.log_mono_right (single_le_sum (fun _ _ => Nat.zero_le _) hi))
          · exact Nat.div_eq_of_lt ((Nat.lt_pow_succ_log_self hb (f i)).trans_le
              (Nat.pow_le_pow_right (by omega) (by simp only [mem_range] at hk; omega)))
        _ = ∑ k ∈ range M, ∑ i ∈ S, f i / b ^ (k + 1) := sum_comm
        _ ≤ _ := sum_le_sum fun k _ => hdiv k
    have hle := Nat.mul_le_mul_left (b - 1) hsum
    rw [mul_sum, sub_one_mul_sum_log_div_pow_eq_sub_sum_digits] at hle
    have hlhs : (∑ i ∈ S, (b - 1) * ∑ k ∈ range (Nat.log b (f i) + 1), f i / b ^ (k + 1)) +
        ∑ i ∈ S, (digits b (f i)).sum = ∑ i ∈ S, f i := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [sub_one_mul_sum_log_div_pow_eq_sub_sum_digits, Nat.sub_add_cancel (digit_sum_le b _)]
    have := digit_sum_le b (∑ i ∈ S, f i)
    omega

end Nat

namespace Cslib.ForMathlib.Nat

open _root_.Nat Finset

variable {p : ℕ}

/-- The digit sum splits additively on `b + p ^ n * a` when `b < p ^ n`, in any base. -/
theorem sum_digits_add_mul_pow (p n a b : ℕ) (hb : b < p ^ n) :
    (digits p (b + p ^ n * a)).sum = (digits p b).sum + (digits p a).sum := by
  induction n generalizing b with
  | zero => simp [show b = 0 by simpa using hb]
  | succ n ih =>
    have hp : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; simp at hb)
    rw [pow_succ'] at hb ⊢
    rw [sum_digits_eq_mod_add_div p (b + _), sum_digits_eq_mod_add_div p b, mul_assoc,
      add_mul_mod_self_left, add_mul_div_left _ _ hp, ih _ (Nat.div_lt_of_lt_mul hb), add_assoc]

/-- All `n` digits of `p ^ n - 1` are `p - 1`. -/
theorem digits_pow_sub_one (hp : 2 ≤ p) :
    ∀ n : ℕ, digits p (p ^ n - 1) = List.replicate n (p - 1)
  | 0 => by simp
  | n + 1 => by
    have hle : p ≤ p * p ^ n := Nat.le_mul_of_pos_right p (by positivity)
    have h : p ^ (n + 1) - 1 = (p - 1) + p * (p ^ n - 1) := by
      rw [pow_succ', Nat.mul_sub_left_distrib, mul_one]
      omega
    rw [h, digits_add p (by omega) _ _ (by omega) (.inl (by omega)), digits_pow_sub_one hp n,
      List.replicate_succ]

/-- The digit sum of `p ^ n - 1` is `n * (p - 1)`, in any base. -/
theorem sum_digits_pow_sub_one (p n : ℕ) : (digits p (p ^ n - 1)).sum = n * (p - 1) := by
  match p with
  | 0 => cases n <;> simp
  | 1 => simp
  | p + 2 => simp [digits_pow_sub_one (p := p + 2) (by omega)]

/-- The digit sum is subadditive, in any base. -/
theorem sum_digits_add_le (p a b : ℕ) :
    (digits p (a + b)).sum ≤ (digits p a).sum + (digits p b).sum := by
  simpa using sum_digits_sum_le p (univ : Finset Bool) fun i => if i then a else b

/-- Reduction modulo `p ^ n - 1` adds up the blocks of `n` digits, so it does not increase the digit
sum, in any base. -/
theorem sum_digits_mod_pow_sub_one_le (p n x : ℕ) :
    (digits p (x % (p ^ n - 1))).sum ≤ (digits p x).sum := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases lt_or_ge (p ^ n) 2 with hq | hq
    · rw [show p ^ n - 1 = 0 by omega, mod_zero]
    rcases lt_or_ge x (p ^ n) with hx | hx
    · rcases (Nat.le_sub_one_of_lt hx).eq_or_lt with rfl | hx
      · simp
      · rw [mod_eq_of_lt hx]
    have hdiv := mod_add_div x (p ^ n)
    have hpos : 0 < x / p ^ n := Nat.div_pos hx (by omega)
    have hmul : p ^ n * (x / p ^ n) = (p ^ n - 1) * (x / p ^ n) + x / p ^ n := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))]
    have hlt : x % p ^ n + x / p ^ n < x := by
      have := Nat.mul_le_mul_right (x / p ^ n) hq
      omega
    have hmod : x % (p ^ n - 1) = (x % p ^ n + x / p ^ n) % (p ^ n - 1) := by
      conv_lhs => rw [← hdiv, hmul, add_left_comm, mul_add_mod]
    rw [hmod]
    refine (ih _ hlt).trans ((sum_digits_add_le p _ _).trans_eq ?_)
    rw [← sum_digits_add_mul_pow p n _ _ (mod_lt x (by omega)), hdiv]

/-- Complementing all `n` digits of `d` complements its digit sum, in any base. -/
theorem sum_digits_pow_sub_one_sub_add (p : ℕ) {n d : ℕ} (hd : d < p ^ n) :
    (digits p (p ^ n - 1 - d)).sum + (digits p d).sum = n * (p - 1) := by
  induction n generalizing d with
  | zero => simp [show d = 0 by simpa using hd]
  | succ n ih =>
    have hp : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
    have hc := Nat.mod_lt d hp
    have ha : d / p < p ^ n := Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])
    obtain ⟨g, hg⟩ : ∃ g, p ^ n = d / p + 1 + g := ⟨p ^ n - (d / p + 1), by omega⟩
    have h : p ^ (n + 1) - 1 - d = (p - 1 - d % p) + p * (p ^ n - 1 - d / p) := by
      have h1 := Nat.div_add_mod d p
      have h2 : p ^ (n + 1) = p * (d / p) + p + p * g := by rw [pow_succ', hg]; ring
      rw [show p ^ n - 1 - d / p = g by omega, h2]
      omega
    rw [sum_digits_eq_mod_add_div p (_ - _ - _), sum_digits_eq_mod_add_div p d, h,
      add_mul_mod_self_left, add_mul_div_left _ _ hp, Nat.mod_eq_of_lt (by omega),
      Nat.div_eq_of_lt (a := p - 1 - d % p) (by omega), zero_add, add_mul, one_mul, ← ih ha]
    omega

/-- A number with digit sum at least `a * (q - 1) + b` is at least `(b + 1) * q ^ a - 1`. -/
theorem succ_mul_pow_le_of_le_sum_digits {q : ℕ} (hq : 1 < q) (a : ℕ) :
    ∀ s b, a * (q - 1) + b ≤ (Nat.digits q s).sum → (b + 1) * q ^ a ≤ s + 1 := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction a with
  | zero =>
    intro s b h
    have := Nat.digit_sum_le (p + 1) s
    simp only [zero_mul, zero_add, pow_zero, mul_one] at h ⊢
    omega
  | succ a ih =>
    intro s b h
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp only [Nat.digits_zero, List.sum_nil, add_mul] at h
      omega
    rw [Nat.digits_def hq hs, List.sum_cons] at h
    have hdiv := Nat.div_add_mod s (p + 1)
    have hc := Nat.mod_lt s (by omega : 0 < p + 1)
    generalize s / (p + 1) = t at *
    generalize s % (p + 1) = c at *
    subst hdiv
    obtain ⟨g, rfl⟩ : ∃ g, p = c + g := ⟨p - c, by omega⟩
    have := ih t (b + g) (by rw [Nat.add_mul] at h; omega)
    have hpos : 1 ≤ (c + g + 1) ^ a := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    generalize (c + g + 1) ^ a = Q at *
    nlinarith [Nat.zero_le (g * Q)]

/-- An `m`-digit number with digit sum at most `s * (q - 1) + t` is at most
`q ^ m - (q - t) * q ^ (m - s - 1)` [Guruswami, Rudra and Sudan,
Exercise 13.18, p. 288][GuruswamiRudraSudan2025]. -/
theorem add_mul_pow_le_of_sum_digits_le {q m s t d : ℕ} (hq : 1 < q) (hs : s < m) (ht : t < q)
    (hd : d < q ^ m) (h : (digits q d).sum ≤ s * (q - 1) + t) :
    d + (q - t) * q ^ (m - s - 1) ≤ q ^ m := by
  obtain ⟨a, rfl⟩ : ∃ a, m = s + 1 + a := ⟨m - (s + 1), by omega⟩
  have hc := sum_digits_pow_sub_one_sub_add q hd
  have := succ_mul_pow_le_of_le_sum_digits hq a (q ^ (s + 1 + a) - 1 - d) (q - 1 - t) (by
    rw [add_mul, add_mul, one_mul] at hc
    omega)
  rw [show q - 1 - t + 1 = q - t by omega] at this
  rw [show s + 1 + a - s - 1 = a by omega]
  omega

/-- The bound in `add_mul_pow_le_of_sum_digits_le` is attained: the number whose top `s` digits are
`q - 1`, followed by the digit `t` and zeros, has digit sum exactly `s * (q - 1) + t`. -/
theorem sum_digits_pow_sub_mul_pow {q m s t : ℕ} (hq : 1 < q) (hs : s < m) (ht : t < q) :
    (digits q (q ^ m - (q - t) * q ^ (m - s - 1))).sum = s * (q - 1) + t := by
  obtain ⟨a, rfl⟩ : ∃ a, m = s + 1 + a := ⟨m - (s + 1), by omega⟩
  rw [show s + 1 + a - s - 1 = a by omega]
  have hpa : 0 < q ^ a := pow_pos (by omega) a
  have hle : (q - t) * q ^ a ≤ q ^ (s + 1 + a) := by
    rw [pow_add, pow_succ]
    exact Nat.mul_le_mul_right _ ((Nat.sub_le q t).trans (Nat.le_mul_of_pos_left q
      (pow_pos (by omega) s)))
  have hpos : 0 < (q - t) * q ^ a := Nat.mul_pos (by omega) hpa
  have hsplit : q ^ (s + 1 + a) - 1 - (q ^ (s + 1 + a) - (q - t) * q ^ a) =
      (q ^ a - 1) + q ^ a * (q - t - 1) := by
    obtain ⟨g, hg⟩ : ∃ g, q - t = g + 1 := ⟨q - t - 1, by omega⟩
    rw [hg, Nat.add_mul, one_mul, mul_comm g] at hle hpos ⊢
    rw [Nat.add_sub_cancel]
    omega
  have hc := sum_digits_pow_sub_one_sub_add q
    (d := q ^ (s + 1 + a) - (q - t) * q ^ a) (n := s + 1 + a) (by omega)
  have hdig : (digits q (q - t - 1)).sum = q - t - 1 := by
    rw [sum_digits_eq_mod_add_div, Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
    simp
  rw [hsplit, sum_digits_add_mul_pow q a _ _ (by omega), sum_digits_pow_sub_one, hdig] at hc
  rw [add_mul, add_mul, one_mul] at hc
  omega

/-- The digits of `a + b` up to any position sum to at most the digits of `a` and `b` up to that
position [Guruswami, Rudra and Sudan, Exercise 13.16, p. 288][GuruswamiRudraSudan2025]. -/
theorem sum_range_digit_add_le {q : ℕ} (hq : 1 < q) (a b i : ℕ) :
    ∑ j ∈ range (i + 1), (a + b) / q ^ j % q ≤
      ∑ j ∈ range (i + 1), (a / q ^ j % q + b / q ^ j % q) := by
  have h (n d : ℕ) : ∑ j ∈ range n, d / q ^ j % q = (digits q (d % q ^ n)).sum := by
    induction n with
    | zero => simp [Nat.mod_one]
    | succ n ih =>
      rw [sum_range_succ, ih, Nat.mod_pow_succ,
        sum_digits_add_mul_pow q n _ _ (Nat.mod_lt _ (pow_pos (by omega) n))]
      congr 1
      rw [sum_digits_eq_mod_add_div, Nat.mod_mod, Nat.div_eq_of_lt (Nat.mod_lt _ (by omega))]
      simp
  rw [sum_add_distrib, h, h, h, Nat.add_mod]
  refine le_trans ?_ (sum_digits_add_le q _ _)
  generalize a % q ^ (i + 1) + b % q ^ (i + 1) = x
  rcases lt_or_ge x (q ^ (i + 1)) with hx | hx
  · rw [Nat.mod_eq_of_lt hx]
  · conv_rhs => rw [← Nat.mod_add_div x (q ^ (i + 1))]
    rw [sum_digits_add_mul_pow q _ _ _ (Nat.mod_lt _ (pow_pos (by omega) _))]
    exact Nat.le_add_right _ _

end Cslib.ForMathlib.Nat
