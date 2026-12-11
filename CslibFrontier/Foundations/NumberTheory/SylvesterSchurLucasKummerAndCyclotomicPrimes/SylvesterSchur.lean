/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Nat

import CslibFrontier.Foundations.NumberTheory.SylvesterSchurLucasKummerAndCyclotomicPrimes.PrimorialAndBertrand
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Sylvester–Schur Theorem via Erdős's Binomial Method

Strictly computable (`0` `noncomputable` public declarations), zero-`Real` and zero-`Complex`
(`assert_not_exists Real`, `assert_not_exists Complex`) formalization of J. J. Sylvester (1892) and
I. Schur's (1929) theorem following P. Erdős's (1934) elementary binomial-coefficient method:

* For all `1 ≤ k ≤ n`, both `∏ j ∈ Finset.Icc 1 k, (n + j)` and `(n + k).choose k` possess a
  prime divisor strictly exceeding `k`.

## Main results

* `Cslib.NumberTheory.SylvesterSchurAndKummer.sylvester_schur_theorem`: Sylvester–Schur prime
  divisor `> k` of `k` consecutive integers exceeding `k` and of `(n + k).choose k`.

## Implementation notes

Assuming for contradiction that every prime divisor of `m.choose k` (`m = n + k ≥ 2 k`) is at most
`k`, `choose_bound_A_and_B` gives two complementary upper bounds:
* **Bound A:** `m.choose k ≤ m ^ π(k)`.
* **Bound B:** `m.choose k ≤ m ^ π(√m) * primorial k`.

Small values of `k` and moderate ranges are discharged by direct witnesses and a prime ladder
(`ss_prime_ladder`). The remaining infinite `(k, m)` plane splits into four Erdős analytic
regimes, each proved in a dedicated helper lemma (`sylvester_schur_large_m_le_2000`,
`sylvester_schur_large_k_m_ge_8k`, `sylvester_schur_mid_region`, `sylvester_schur_low_region`),
using the three-term primorial bound `primorial_pow_five_lt_and_lt_four_pow` and the sieve bounds
from `PrimorialAndBertrand`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.NumberTheory.SylvesterSchurAndKummer

open scoped BigOperators

/-! ### Binomial upper and lower bounds -/

section BinomialBounds

private theorem choose_add_mul_factorial (x y : ℕ) :
    (x + y).choose y * y.factorial = ∏ r ∈ Finset.Icc 1 y, (x + r) := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos y), ← ih, Nat.factorial_succ]
    have h1 : (x + (y + 1)).choose (y + 1) * (y + 1) = (x + y + 1) * (x + y).choose y := by
      rw [← Nat.add_assoc]
      exact (Nat.add_one_mul_choose_eq (x + y) y).symm
    calc
      (x + (y + 1)).choose (y + 1) * ((y + 1) * y.factorial)
        = ((x + (y + 1)).choose (y + 1) * (y + 1)) * y.factorial := by ring
      _ = (x + y + 1) * (x + y).choose y * y.factorial := by rw [h1]
      _ = (x + y).choose y * y.factorial * (x + (y + 1)) := by ring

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
    have hsub : A ⊆ Finset.range (m + 1) := fun p hp => by
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hp).left
      exact Finset.mem_range.mpr (by omega)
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
  · calc
      ∏ p ∈ A, f p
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
      calc
        ∏ p ∈ A1, f p
          ≤ ∏ _p ∈ A1, m := Finset.prod_le_prod fun p _ => Nat.pow_factorization_choose_le hm_pos
        _ = m ^ A1.card := Finset.prod_const m
        _ ≤ m ^ ((Finset.range (Nat.sqrt m + 1)).filter Nat.Prime).card :=
            Nat.pow_le_pow_right hm_pos (Finset.card_le_card hsub)
    · calc
        ∏ p ∈ A2, f p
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
            | zero => simp
            | succ k' =>
              rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
                Finset.prod_range_succ', Finset.prod_range_succ]
              have hshift : ∏ j ∈ Finset.range k', (m + 1 - (j + 1)) =
                  ∏ j ∈ Finset.range k', (m - j) :=
                Finset.prod_congr rfl fun j _ => Nat.succ_sub_succ m j
              rw [Nat.sub_zero, Nat.succ_sub_succ, hshift]
              ring
          calc
            (m + 1 - k) * (m + 1).choose k * k.factorial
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
          | zero => simp
          | succ t iht =>
            have hprev := iht (by omega)
            have hstep2 : (m + 1 - (t + 1)) * (m + 1) ≤ (m + 1 - t) * m := by
              have hsub : m + 1 - t = (m + 1 - (t + 1)) + 1 := by omega
              rw [hsub, Nat.mul_succ, Nat.succ_mul]
              omega
            calc
              (m + 1 - (t + 1)) * (m + 1) ^ (t + 1)
                = ((m + 1 - (t + 1)) * (m + 1)) * (m + 1) ^ t := by
                  rw [pow_succ']
                  ring
              _ ≤ ((m + 1 - t) * m) * (m + 1) ^ t := Nat.mul_le_mul_right _ hstep2
              _ = m * ((m + 1 - t) * (m + 1) ^ t) := by ring
              _ ≤ m * ((m + 1) * m ^ t) := Nat.mul_le_mul_left m hprev
              _ = (m + 1) * m ^ (t + 1) := by
                  rw [pow_succ']
                  ring
        exact hgen r (hr.trans hkm)
      have hpos : 0 < m + 1 - k := by omega
      refine Nat.le_of_mul_le_mul_left ?_ hpos
      calc
        (m + 1 - k) * (m.choose k * (m + 1) ^ r)
          = m.choose k * ((m + 1 - k) * (m + 1) ^ r) := by ring
        _ ≤ m.choose k * ((m + 1) * m ^ r) := Nat.mul_le_mul_left _ hpow_le
        _ = ((m + 1) * m.choose k) * m ^ r := by ring
        _ = ((m + 1 - k) * (m + 1).choose k) * m ^ r := by rw [← hid]
        _ = (m + 1 - k) * ((m + 1).choose k * m ^ r) := by ring
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · have hk0 : k = 0 := by omega
      have hr0 : r = 0 := by omega
      subst hk0 hr0
      simp
    · have hm_pos : 0 < m ^ r := pow_pos hmpos r
      refine Nat.le_of_mul_le_mul_right ?_ hm_pos
      calc
        m₁.choose k * (m + 1) ^ r * m ^ r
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
  calc
    m ^ k * k.factorial ≤ k ^ k * (k.factorial * m.choose k) := hprod
    _ = k ^ k * m.choose k * k.factorial := by ring

private theorem choose_ge_pow_of_mul_le {m k t : ℕ} (ht : t * k ≤ m) :
    t ^ k ≤ m.choose k := by
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · rw [zero_pow hkpos.ne']
      exact Nat.zero_le _
  · rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · have hkm : k ≤ m := le_trans (Nat.le_mul_of_pos_left k htpos) ht
      have h1 := choose_mul_pow_ge hkm
      have hpow : (t * k) ^ k ≤ m ^ k := Nat.pow_le_pow_left ht k
      rw [mul_pow] at hpow
      refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hkpos k)
      calc
        t ^ k * k ^ k ≤ m ^ k := hpow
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
        rw [← choose_add_mul_factorial]
        simpa only [Nat.add_sub_cancel] using
          (Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left r x)).symm
    have hch : ∀ s : ℕ, (m * s).choose s * (s.factorial * (d * s).factorial) = (m * s).factorial :=
      fun s => by
        have h := Nat.choose_mul_factorial_mul_factorial
          (Nat.le_mul_of_pos_left s (by omega : 0 < m))
        have hsub : m * s - s = d * s := by
          rw [hmd, Nat.add_mul, one_mul, Nat.add_sub_cancel]
        rwa [hsub, mul_assoc] at h
    have hge : k₀ ≤ k := le_of_lt hlt
    clear hlt
    induction k, hge using Nat.le_induction with
    | base => exact hbase k₀ le_rfl
    | succ t ht ih =>
      have hprod_mono : (∏ j ∈ Finset.Icc 1 d, (m * k₀ + j)) *
          (∏ j ∈ Finset.Icc 1 d, (d * t + j)) ≤
          (∏ j ∈ Finset.Icc 1 d, (d * k₀ + j)) * (∏ j ∈ Finset.Icc 1 d, (m * t + j)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod fun j _ => ?_
        obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
        have heq : (m * k₀ + j) * (d * (k₀ + u) + j) + j * u =
            (d * k₀ + j) * (m * (k₀ + u) + j) := by
          rw [hmd]
          ring
        exact le_trans (Nat.le_add_right _ (j * u)) (le_of_eq heq)
      have hpoly0 : a * ∏ j ∈ Finset.Icc 1 d, (d * t + j) ≤
          m * ∏ j ∈ Finset.Icc 1 d, (m * t + j) := by
        refine Nat.le_of_mul_le_mul_left ?_
          (Finset.prod_pos fun j hj => by
            have := (Finset.mem_Icc.mp hj).left
            omega : 0 < ∏ j ∈ Finset.Icc 1 d, (m * k₀ + j))
        calc
          (∏ j ∈ Finset.Icc 1 d, (m * k₀ + j)) * (a * ∏ j ∈ Finset.Icc 1 d, (d * t + j))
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
        calc
          a * (m * t).choose t *
              ((t + 1).factorial * (d * (t + 1)).factorial * (t.factorial * (d * t).factorial))
            = a * ((t + 1) * ∏ j ∈ Finset.Icc 1 d, (d * t + j)) *
                ((m * t).factorial * (t.factorial * (d * t).factorial)) := by
                rw [mul_assoc a, mul_left_comm ((m * t).choose t), hch t, Nat.factorial_succ t,
                  Nat.mul_succ d t, hfac_add]
                ring
          _ ≤ (∏ j ∈ Finset.Icc 1 m, (m * t + j)) *
                ((m * t).factorial * (t.factorial * (d * t).factorial)) :=
                Nat.mul_le_mul_right _ hpoly
          _ = _ := by
                rw [← mul_assoc, ← hfac_add (m * t) m, ← Nat.mul_succ, ← hch (t + 1)]
                ring
      calc
        a ^ (t + 1) = a * a ^ t := pow_succ' a t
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

end BinomialBounds

/-! ### Asymptotic inequalities and prime ladder -/

section AsymptoticBounds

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
      have heq : u - 3 + 3 = u := by omega
      rwa [heq] at hres

private theorem sqrt_mul_bounds {a k m b : ℕ} (ha : 0 < a) (hb : b ^ 2 ≤ a * k)
    (hm : m < a * k) :
    b ≤ Nat.sqrt (a * k) ∧
      Nat.sqrt (a * k) ^ 2 / a ≤ k ∧
      m < (Nat.sqrt (a * k) + 1) ^ 2 ∧
      Nat.sqrt m ≤ Nat.sqrt (a * k) := by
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
    calc
      6 ^ 20 * (w + 1) ^ 170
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
      calc
        14 ^ (10 * q) * (w + 4) ^ (10 * q) = (14 * (w + 4)) ^ (10 * q) := (mul_pow _ _ _).symm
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
        calc
          (w + 4) ^ 10 ≤ (2 ^ (w / 5 - 2)) ^ 10 := Nat.pow_le_pow_left hlin 10
          _ = 2 ^ (10 * (w / 5 - 2)) := by rw [← pow_mul, mul_comm]
          _ ≤ 2 ^ (2 * w - 20) := Nat.pow_le_pow_right (by decide) (by omega)
      calc
        2 ^ (w / 3 + 2) * (w + 4) ^ 10
          ≤ 2 ^ (w / 3 + 2) * 2 ^ (2 * w - 20) := Nat.mul_le_mul_left _ ht_le
        _ = 2 ^ (w / 3 + 2 + (2 * w - 20)) := (pow_add _ _ _).symm
        _ ≤ 2 ^ (12 * (w / 4)) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = (2 ^ 4) ^ (3 * (w / 4)) := by
            rw [← pow_mul]
            congr 1
            ring
        _ ≤ 18 ^ (3 * (w / 4)) := Nat.pow_le_pow_left (by decide) _
    have hsplit : (w + 3) ^ 2 / 8 = w ^ 2 / 8 + ((w + 3) ^ 2 / 8 - w ^ 2 / 8) := by
      clear ih hrat hw_pow
      have : w ^ 2 / 8 ≤ (w + 3) ^ 2 / 8 := Nat.div_le_div_right (Nat.pow_le_pow_left (by omega) 2)
      omega
    have hexp_step : 10 * ((w + 3) / 3 + 2) = 10 * (w / 3 + 2) + 10 := by
      clear ih hrat hw_pow hsplit
      omega
    rw [hexp_step, pow_add]
    calc
      6 ^ 20 * ((w + 4) ^ (10 * (w / 3 + 2)) * (w + 4) ^ 10)
        ≤ 6 ^ 20 * ((2 ^ (w / 3 + 2) * (w + 1) ^ (10 * (w / 3 + 2))) * (w + 4) ^ 10) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hrat)
      _ = (6 ^ 20 * (w + 1) ^ (10 * (w / 3 + 2))) * (2 ^ (w / 3 + 2) * (w + 4) ^ 10) := by
          ac_rfl
      _ < 18 ^ (w ^ 2 / 8) * 18 ^ ((w + 3) ^ 2 / 8 - w ^ 2 / 8) :=
          lt_of_lt_of_le
            (Nat.mul_lt_mul_of_pos_right ih
              (mul_pos (pow_pos (by decide) _) (pow_pos (by omega) _)))
            (Nat.mul_le_mul_left _ hw_pow)
      _ = 18 ^ ((w + 3) ^ 2 / 8) := by rw [← pow_add, ← hsplit]
  refine nat_step3_induction hbase (fun w hw ih => ?_) hu
  have hadd : w + 3 + 1 = w + 4 := by omega
  simpa only [hadd] using hstep w hw ih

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
      have h25 : (2 : ℕ) ^ 5 = 32 := rfl
      have hE : (2 * (w + 1) ^ 2) ^ 5 * ((w + 1) ^ 2) ^ (10 * (w / 3 + 2)) =
          32 * (w + 1) ^ (20 * (w / 3 + 2) + 10) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add, h25]
        have hexp : 2 * 5 + 2 * (10 * (w / 3 + 2)) = 20 * (w / 3 + 2) + 10 := by omega
        rw [hexp]
      rw [mul_assoc, hE]
      obtain ⟨r, hr⟩ : ∃ r, w ^ 2 / 3 = 3 + 7 * c + r := ⟨w ^ 2 / 3 - (3 + 7 * c), by omega⟩
      calc
        729 ^ (w ^ 2 / 3) * (32 * (w + 1) ^ (20 * (w / 3 + 2) + 10))
          ≤ 729 ^ (w ^ 2 / 3) * (32 * 56 ^ (3 * c)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 32
              ((Nat.pow_le_pow_left (by omega : w + 1 ≤ 56) _).trans
                (Nat.pow_le_pow_right (by decide) hc2)))
        _ = (32 * 729 ^ 3) * (56 ^ 3 * 729 ^ 7) ^ c * 729 ^ r := by
            rw [hr, pow_add, pow_add, mul_pow, ← pow_mul, ← pow_mul]
            ac_rfl
        _ < 4096 ^ 3 * (4096 ^ 7) ^ c * 4096 ^ r :=
            lt_of_lt_of_le
              (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h32
                (pow_pos (mul_pos (pow_pos (by decide : 0 < 56) 3)
                  (pow_pos (by decide : 0 < 729) 7)) c)) (pow_pos (by decide : 0 < 729) r))
              (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_of_lt h56) c))
                (Nat.pow_le_pow_left (by decide) r))
        _ = 4096 ^ (w ^ 2 / 3) := by rw [hr, pow_add, pow_add, ← pow_mul]
    by_cases hw53 : w = 53
    · subst hw53
      exact hstep_base 130 (by decide) (by decide)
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
      have hsq : (w + 3) ^ 2 = w ^ 2 + 3 * (2 * w + 3) := by ring
      rw [hsq, Nat.add_mul_div_left _ _ (by decide)]
    have h25 : (2 : ℕ) ^ 5 = 32 := rfl
    have hlhs_rw : (2 * (w + 1) ^ 2) ^ 5 * ((w + 1) ^ 2) ^ (10 * (w / 3 + 2)) =
        32 * (w + 1) ^ E := by
      clear ih hbase hdiv3
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add, h25]
      exact congrArg (fun e => 32 * (w + 1) ^ e) (by omega)
    have hlhs_rw3 : (2 * (w + 4) ^ 2) ^ 5 * ((w + 4) ^ 2) ^ (10 * ((w + 3) / 3 + 2)) =
        32 * (w + 4) ^ E * (w + 4) ^ 20 := by
      clear ih hbase hdiv3 hlhs_rw
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add, mul_assoc, ← pow_add, h25]
      exact congrArg (fun e => 32 * (w + 4) ^ e) (by omega)
    have hrat : (w + 4) ^ E ≤ 2 ^ K * (w + 1) ^ E := by
      clear ih hbase hdiv3 hlhs_rw hlhs_rw3
      have hE_le : E ≤ 12 * K := by omega
      refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (by decide : 0 < 53) (12 * K))
      have hsplit53 : 53 ^ (12 * K) = 53 ^ E * 53 ^ (12 * K - E) := by
        rw [← pow_add, Nat.add_sub_of_le hE_le]
      calc
        53 ^ (12 * K) * (w + 4) ^ E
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
      have h4 : (4 : ℕ) = 2 ^ 2 := rfl
      calc
        2 ^ K * (w + 4) ^ 20 ≤ 2 ^ K * (2 ^ (w / 6 - 2)) ^ 20 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlin 20)
        _ = 2 ^ (K + 20 * (w / 6 - 2)) := by rw [← pow_mul, mul_comm _ 20, ← pow_add]
        _ ≤ 2 ^ (2 * (2 * w + 3)) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 4 ^ (2 * w + 3) := by rw [h4, ← pow_mul]
        _ ≤ 5 ^ (2 * w + 3) := Nat.pow_le_pow_left (by decide) _
    rw [hdiv3, mul_assoc, hlhs_rw3, pow_add 729, pow_add 4096]
    rw [mul_assoc, hlhs_rw] at ih
    calc
      729 ^ (w ^ 2 / 3) * 729 ^ (2 * w + 3) * (32 * (w + 4) ^ E * (w + 4) ^ 20)
        ≤ 729 ^ (w ^ 2 / 3) * 729 ^ (2 * w + 3) * (32 * (2 ^ K * (w + 1) ^ E) * (w + 4) ^ 20) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 hrat))
      _ = (729 ^ (w ^ 2 / 3) * (32 * (w + 1) ^ E)) *
            (729 ^ (2 * w + 3) * (2 ^ K * (w + 4) ^ 20)) := by
          have hreassoc : ∀ a b c d x : ℕ,
              a * b * (32 * (c * x) * d) = (a * (32 * x)) * (b * (c * d)) := fun _ _ _ _ _ => by
            ring
          exact hreassoc _ _ _ _ _
      _ < 4096 ^ (w ^ 2 / 3) * (729 ^ (2 * w + 3) * (2 ^ K * (w + 4) ^ 20)) :=
          Nat.mul_lt_mul_of_pos_right ih (mul_pos (pow_pos (by decide) _)
            (mul_pos (pow_pos (by decide) _) (pow_pos (by omega) _)))
      _ ≤ 4096 ^ (w ^ 2 / 3) * (729 ^ (2 * w + 3) * 5 ^ (2 * w + 3)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw_pow)
      _ ≤ 4096 ^ (w ^ 2 / 3) * 4096 ^ (2 * w + 3) := by
          refine Nat.mul_le_mul_left _ ?_
          rw [← mul_pow]
          exact Nat.pow_le_pow_left (by decide) _
  refine nat_step3_induction hbase (fun w hw ih => ?_) hu
  have hadd : w + 3 + 1 = w + 4 := by omega
  rw [hadd]
  exact hstep w hw ih

private theorem ss_r2_large_k {k s : ℕ} (hk : 2001 ≤ k) (hsk : s ^ 4 < k ^ 3) :
    (s + 1) ^ (10 * (s / 3 + 2)) < 75 ^ k := by
  have h75 : 2 ^ (6 * k) < 75 ^ k := by
    calc
      2 ^ (6 * k) = (2 ^ 6) ^ k := pow_mul 2 6 k
      _ < 75 ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
  refine lt_of_le_of_lt ?_ h75
  have hpow_6k : ∀ d : ℕ, s + 1 ≤ 2 ^ d → d * (10 * (s / 3 + 2)) ≤ 6 * k →
      (s + 1) ^ (10 * (s / 3 + 2)) ≤ 2 ^ (6 * k) := fun d h1 h2 => by
    calc
      (s + 1) ^ (10 * (s / 3 + 2))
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
        SylvesterSchurAndKummer.mul_succ_cube_le_mul_two_pow (a := 8) (b := 27) (m₀ := 9)
          (by decide) hb9 (by decide)
      have h6k : 10 * (b + 1) * (s / 3 + 2) ≤ 6 * k := by
        have hlin : 10 * (b + 1) * (s / 3 + 2) ≤ 4 * (b + 1) * s := by
          have : 10 * (s / 3 + 2) ≤ 4 * s := by omega
          have hmul := Nat.mul_le_mul_left (b + 1) this
          calc
            10 * (b + 1) * (s / 3 + 2) = (b + 1) * (10 * (s / 3 + 2)) := by ring
            _ ≤ (b + 1) * (4 * s) := hmul
            _ = 4 * (b + 1) * s := by ring
        have hcube : (4 * (b + 1) * s) ^ 3 ≤ (6 * k) ^ 3 := by
          calc
            (4 * (b + 1) * s) ^ 3 = 8 * (8 * (b + 1) ^ 3) * s ^ 3 := by ring
            _ ≤ 8 * (27 * 2 ^ b) * s ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 h8)
            _ ≤ 8 * (27 * s) * s ^ 3 := Nat.mul_le_mul_right _
                (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left 27 hbs))
            _ = 216 * s ^ 4 := by ring
            _ ≤ 216 * k ^ 3 := Nat.mul_le_mul_left 216 (le_of_lt hsk)
            _ = (6 * k) ^ 3 := by ring
        by_contra hgt
        have := Nat.pow_lt_pow_left (show 6 * k < 4 * (b + 1) * s by omega) (by decide : 3 ≠ 0)
        omega
      refine hpow_6k (b + 1) hsb ?_
      rw [← mul_assoc, mul_comm (b + 1) 10]
      exact h6k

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
  obtain ⟨lo, p, hlo, hp, hnp, hple⟩ :=
    SylvesterSchurAndKummer.exists_mem_of_ladder id
      (fun a p => decide (p ≤ step a)) 1872 (n := n)
      (by rcases hreg with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega) 8 ps
      (by rcases hreg with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega) hch
  exact ⟨p, hpr p hp, hnp, (of_decide_eq_true hple).trans (hstep_le lo hlo)⟩

end AsymptoticBounds

/-! ### Erdős's four analytic contradiction regimes and main theorem -/

section ErdosRegimes

private theorem sylvester_schur_large_m_le_2000 {k m : ℕ} (hk13 : 13 ≤ k) (hk2000 : k ≤ 2000)
    (hm8k : 8 * k ≤ m)
    (hA : m.choose k ≤ m ^ ((Finset.range (k + 1)).filter Nat.Prime).card) : False := by
  have hpi_k := SylvesterSchurAndKummer.card_primes_le_four_fifteenths_add_four k
  have hrat_lem : ∀ (lo B ratio : ℕ), 1 ≤ lo → lo ≤ k → 8 * k ≤ B →
      ratio * B ^ 4 ≤ 18 ^ 15 → 10 ^ 15 * B ^ 60 < ratio ^ lo →
      10 * (8 * k) ^ (4 * k / 15 + 4) < 18 ^ k := by
    intro lo B ratio hlo1 hlo hB hmul hbase
    have hBpos : 0 < B := by omega
    have hrpos : 0 < ratio := by
      rcases Nat.eq_zero_or_pos ratio with rfl | h
      · rw [zero_pow (by omega)] at hbase
        omega
      · exact h
    have h15 : (10 * (8 * k) ^ (4 * k / 15 + 4)) ^ 15 < (18 ^ k) ^ 15 := by
      have h4k : 15 * (4 * k / 15 + 4) ≤ 4 * k + 60 := by omega
      calc
        (10 * (8 * k) ^ (4 * k / 15 + 4)) ^ 15
          ≤ (10 * B ^ (4 * k / 15 + 4)) ^ 15 :=
            Nat.pow_le_pow_left (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hB _)) 15
        _ = 10 ^ 15 * B ^ (15 * (4 * k / 15 + 4)) := by rw [mul_pow, ← pow_mul, mul_comm _ 15]
        _ ≤ 10 ^ 15 * B ^ (4 * k + 60) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hBpos h4k)
        _ = (10 ^ 15 * B ^ 60) * (B ^ 4) ^ k := by
            rw [pow_add, ← pow_mul]
            ac_rfl
        _ < ratio ^ lo * (B ^ 4) ^ k :=
            Nat.mul_lt_mul_of_pos_right hbase (pow_pos (pow_pos hBpos 4) k)
        _ ≤ ratio ^ k * (B ^ 4) ^ k :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hrpos hlo)
        _ = (ratio * B ^ 4) ^ k := (mul_pow _ _ k).symm
        _ ≤ (18 ^ 15) ^ k := Nat.pow_le_pow_left hmul k
        _ = (18 ^ k) ^ 15 := by rw [← pow_mul, ← pow_mul, mul_comm]
    by_contra hge
    have := Nat.pow_le_pow_left (show 18 ^ k ≤ 10 * (8 * k) ^ (4 * k / 15 + 4) by omega) 15
    omega
  have h18_gt : 10 * (8 * k) ^ (4 * k / 15 + 4) < 18 ^ k := by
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
    (by omega) (by omega) (by omega) hm8k hc8
  have hA' : m.choose k ≤ m ^ (4 * k / 15 + 4) :=
    hA.trans (Nat.pow_le_pow_right (by omega) hpi_k)
  omega

private theorem sylvester_schur_large_k_m_ge_8k {k m : ℕ} (hk2001 : 2001 ≤ k) (hm8k : 8 * k ≤ m)
    (hA : m.choose k ≤ m ^ ((Finset.range (k + 1)).filter Nat.Prime).card)
    (hB : m.choose k ≤ m ^ ((Finset.range (Nat.sqrt m + 1)).filter Nat.Prime).card * primorial k) :
    False := by
  have hpi_k := SylvesterSchurAndKummer.card_primes_le_four_fifteenths_add_four k
  have hpi_s := SylvesterSchurAndKummer.card_primes_le_div_three_add_two (Nat.sqrt m)
  have hprim := (primorial_pow_five_lt_and_lt_four_pow (by omega : 1 ≤ k)).left
  by_cases hm3 : k ^ 3 ≤ m ^ 2
  · -- Sub-regime `m ^ 2 ≥ k ^ 3`: Bound A contradicts `m ^ k ≤ k ^ k * m.choose k`.
    have hmk := choose_mul_pow_ge (show k ≤ m by omega)
    have hA' : m.choose k ≤ m ^ (4 * k / 15 + 4) :=
      hA.trans (Nat.pow_le_pow_right (by omega) hpi_k)
    have hmk' : m ^ k ≤ k ^ k * m ^ (4 * k / 15 + 4) :=
      hmk.trans (Nat.mul_le_mul_left _ hA')
    have hsub : m ^ (k - (4 * k / 15 + 4)) ≤ k ^ k := by
      refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (by omega : 0 < m) (4 * k / 15 + 4))
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
      exact hmk'
    have hsq : (m ^ (k - (4 * k / 15 + 4))) ^ 2 ≤ (k ^ k) ^ 2 := Nat.pow_le_pow_left hsub 2
    have hgt : k ^ (2 * k) < (m ^ 2) ^ (k - (4 * k / 15 + 4)) := by
      calc
        k ^ (2 * k) < k ^ (3 * (k - (4 * k / 15 + 4))) :=
          Nat.pow_lt_pow_right (by omega) (by omega)
        _ = (k ^ 3) ^ (k - (4 * k / 15 + 4)) := pow_mul _ _ _
        _ ≤ (m ^ 2) ^ (k - (4 * k / 15 + 4)) := Nat.pow_le_pow_left hm3 _
    have hsq' : (m ^ 2) ^ (k - (4 * k / 15 + 4)) ≤ k ^ (2 * k) := by
      calc
        (m ^ 2) ^ (k - (4 * k / 15 + 4))
          = (m ^ (k - (4 * k / 15 + 4))) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (k ^ k) ^ 2 := hsq
        _ = k ^ (2 * k) := by rw [← pow_mul, mul_comm]
    omega
  · -- Sub-regime `m ^ 2 < k ^ 3`: Bound B and `8 ^ k ≤ m.choose k` contradict `ss_r2_large_k`.
    have hsk : Nat.sqrt m ^ 4 < k ^ 3 := by
      have hsq : Nat.sqrt m ^ 2 ≤ m := by simpa only [sq] using Nat.sqrt_le m
      have h4 : Nat.sqrt m ^ 4 ≤ m ^ 2 := by
        calc
          Nat.sqrt m ^ 4 = (Nat.sqrt m ^ 2) ^ 2 := by ring
          _ ≤ m ^ 2 := Nat.pow_le_pow_left hsq 2
      omega
    have hcb8 : 8 ^ k ≤ m.choose k := choose_ge_pow_of_mul_le hm8k
    have hB5 : (8 ^ k) ^ 5 < (m ^ (Nat.sqrt m / 3 + 2)) ^ 5 * 432 ^ k := by
      have h1 : m.choose k ≤ m ^ (Nat.sqrt m / 3 + 2) * primorial k :=
        hB.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hpi_s))
      calc
        (8 ^ k) ^ 5 ≤ m.choose k ^ 5 := Nat.pow_le_pow_left hcb8 5
        _ ≤ (m ^ (Nat.sqrt m / 3 + 2) * primorial k) ^ 5 := Nat.pow_le_pow_left h1 5
        _ = (m ^ (Nat.sqrt m / 3 + 2)) ^ 5 * primorial k ^ 5 := mul_pow _ _ 5
        _ < (m ^ (Nat.sqrt m / 3 + 2)) ^ 5 * 432 ^ k :=
            Nat.mul_lt_mul_of_pos_left hprim (pow_pos (pow_pos (by omega) _) 5)
    have h75_lt : 75 ^ k < (Nat.sqrt m + 1) ^ (10 * (Nat.sqrt m / 3 + 2)) := by
      have hm_lt : m < (Nat.sqrt m + 1) ^ 2 := by simpa only [sq] using Nat.lt_succ_sqrt m
      refine Nat.lt_of_mul_lt_mul_right (a := 432 ^ k) ?_
      calc
        75 ^ k * 432 ^ k = (75 * 432) ^ k := (mul_pow _ _ k).symm
        _ ≤ (8 ^ 5) ^ k := Nat.pow_le_pow_left (by decide) k
        _ = (8 ^ k) ^ 5 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (m ^ (Nat.sqrt m / 3 + 2)) ^ 5 * 432 ^ k := hB5
        _ ≤ (((Nat.sqrt m + 1) ^ 2) ^ (Nat.sqrt m / 3 + 2)) ^ 5 * 432 ^ k :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
              (Nat.pow_le_pow_left (le_of_lt hm_lt) _) 5)
        _ = (Nat.sqrt m + 1) ^ (10 * (Nat.sqrt m / 3 + 2)) * 432 ^ k := by
            rw [← pow_mul, ← pow_mul]
            congr 2
            ring
    have hasymp := ss_r2_large_k hk2001 hsk
    omega

private theorem sylvester_schur_mid_region {k m : ℕ} (hk254 : 254 ≤ k) (hm3k : 3 * k ≤ m)
    (hm8k : m < 8 * k)
    (hB : m.choose k ≤ m ^ ((Finset.range (Nat.sqrt m + 1)).filter Nat.Prime).card * primorial k) :
    False := by
  have hpi_s := SylvesterSchurAndKummer.card_primes_le_div_three_add_two (Nat.sqrt m)
  have hprim := (primorial_pow_five_lt_and_lt_four_pow (by omega : 1 ≤ k)).left
  have hch_mono : (3 * k).choose k ≤ m.choose k := Nat.choose_le_choose k hm3k
  have h6k : 6 ^ k ≤ 6 ^ 4 * m.choose k :=
    (six_pow_four_mul_choose_three_ge k).trans (Nat.mul_le_mul_left _ hch_mono)
  have hB5 : (6 ^ k) ^ 5 < (6 ^ 4) ^ 5 * (m ^ (Nat.sqrt m / 3 + 2)) ^ 5 * 432 ^ k := by
    have h1 : m.choose k ≤ m ^ (Nat.sqrt m / 3 + 2) * primorial k :=
      hB.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hpi_s))
    calc
      (6 ^ k) ^ 5 ≤ (6 ^ 4 * m.choose k) ^ 5 := Nat.pow_le_pow_left h6k 5
      _ ≤ (6 ^ 4 * (m ^ (Nat.sqrt m / 3 + 2) * primorial k)) ^ 5 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h1) 5
      _ = (6 ^ 4) ^ 5 * (m ^ (Nat.sqrt m / 3 + 2)) ^ 5 * primorial k ^ 5 := by
          rw [mul_pow, mul_pow]
          ac_rfl
      _ < (6 ^ 4) ^ 5 * (m ^ (Nat.sqrt m / 3 + 2)) ^ 5 * 432 ^ k :=
          Nat.mul_lt_mul_of_pos_left hprim
            (mul_pos (pow_pos (by decide) 5) (pow_pos (pow_pos (by omega) _) 5))
  set u := Nat.sqrt (8 * k)
  obtain ⟨hu45, hu_k, hm_lt, hsq_le⟩ :=
    sqrt_mul_bounds (a := 8) (k := k) (m := m) (b := 45) (by decide) (by omega) hm8k
  have h18_432 : (18 * 432 : ℕ) = 6 ^ 5 := by decide
  have hexp10 : 2 * ((u / 3 + 2) * 5) = 10 * (u / 3 + 2) := by omega
  have h18_lt : 18 ^ (u ^ 2 / 8) < 6 ^ 20 * (u + 1) ^ (10 * (u / 3 + 2)) := by
    refine Nat.lt_of_mul_lt_mul_right (a := 432 ^ k) ?_
    calc
      18 ^ (u ^ 2 / 8) * 432 ^ k
        ≤ 18 ^ k * 432 ^ k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hu_k)
      _ = (18 * 432) ^ k := (mul_pow 18 432 k).symm
      _ = (6 ^ k) ^ 5 := by rw [h18_432, ← pow_mul, ← pow_mul, mul_comm]
      _ < (6 ^ 4) ^ 5 * (m ^ (Nat.sqrt m / 3 + 2)) ^ 5 * 432 ^ k := hB5
      _ ≤ 6 ^ 20 * (((u + 1) ^ 2) ^ (u / 3 + 2)) ^ 5 * 432 ^ k := by
          rw [← pow_mul 6 4 5]
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 5))
          calc
            m ^ (Nat.sqrt m / 3 + 2)
              ≤ m ^ (u / 3 + 2) := Nat.pow_le_pow_right (by omega) (by omega)
            _ ≤ ((u + 1) ^ 2) ^ (u / 3 + 2) := Nat.pow_le_pow_left (le_of_lt hm_lt) _
      _ = 6 ^ 20 * (u + 1) ^ (10 * (u / 3 + 2)) * 432 ^ k := by
          rw [← pow_mul, ← pow_mul, hexp10]
  exact lt_asymm h18_lt (ss_r3_asymp hu45)

private theorem sylvester_schur_low_region {k m : ℕ} (hk937 : 937 ≤ k) (hm2k : 2 * k ≤ m)
    (hm3k : m < 3 * k)
    (hB : m.choose k ≤ m ^ ((Finset.range (Nat.sqrt m + 1)).filter Nat.Prime).card * primorial k) :
    False := by
  have hpi_s := SylvesterSchurAndKummer.card_primes_le_div_three_add_two (Nat.sqrt m)
  have hprim := (primorial_pow_five_lt_and_lt_four_pow (by omega : 1 ≤ k)).left
  have hch_mono : k.centralBinom ≤ m.choose k := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact Nat.choose_le_choose k hm2k
  have h4k' : 4 ^ (2 * k) ≤ 4 * k * m.choose k ^ 2 :=
    (SylvesterSchurAndKummer.four_pow_le_four_mul_centralBinom_sq (by omega : 1 ≤ k)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hch_mono 2))
  have h25 : 2 * 5 = 10 := rfl
  have hB10 : (4 ^ (2 * k)) ^ 5 <
      (4 * k) ^ 5 * (m ^ (Nat.sqrt m / 3 + 2)) ^ 10 * (432 ^ k) ^ 2 := by
    have h1 : m.choose k ≤ m ^ (Nat.sqrt m / 3 + 2) * primorial k :=
      hB.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hpi_s))
    calc
      (4 ^ (2 * k)) ^ 5 ≤ (4 * k * m.choose k ^ 2) ^ 5 := Nat.pow_le_pow_left h4k' 5
      _ ≤ (4 * k * (m ^ (Nat.sqrt m / 3 + 2) * primorial k) ^ 2) ^ 5 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)) 5
      _ = (4 * k) ^ 5 * (m ^ (Nat.sqrt m / 3 + 2)) ^ 10 * (primorial k ^ 5) ^ 2 := by
          rw [mul_pow (4 * k), mul_pow (m ^ _), mul_pow ((m ^ _) ^ 2),
            ← pow_mul (m ^ _), ← pow_mul (primorial k), ← pow_mul (primorial k), h25]
          exact (mul_assoc _ _ _).symm
      _ < (4 * k) ^ 5 * (m ^ (Nat.sqrt m / 3 + 2)) ^ 10 * (432 ^ k) ^ 2 :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hprim (by decide))
            (mul_pos (pow_pos (by omega) 5) (pow_pos (pow_pos (by omega) _) 10))
  set u := Nat.sqrt (3 * k)
  obtain ⟨hu53, hu_k, hm_lt, hsq_le⟩ :=
    sqrt_mul_bounds (a := 3) (k := k) (m := m) (b := 53) (by decide) (by omega) hm3k
  have h4k_le : 4 * k ≤ 2 * (u + 1) ^ 2 := by
    have h1 : 3 * k < (u + 1) ^ 2 := by simpa only [sq] using Nat.lt_succ_sqrt (3 * k)
    omega
  have h256_4096 : (256 * 4096 : ℕ) = 4 ^ 10 := by decide
  have h256_729 : (256 * 729 : ℕ) = 432 ^ 2 := by decide
  have h10k : 10 * k = 2 * k * 5 := by omega
  have hdiv1 : 256 ^ k * 4096 ^ k = (4 ^ (2 * k)) ^ 5 := by
    rw [← mul_pow, h256_4096, ← pow_mul, ← pow_mul, h10k]
  have hdiv2 : (432 ^ k) ^ 2 = 256 ^ k * 729 ^ k := by
    rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow, h256_729]
  have h4096_k : 4096 ^ k < 729 ^ k * (4 * k) ^ 5 * (m ^ (Nat.sqrt m / 3 + 2)) ^ 10 := by
    refine Nat.lt_of_mul_lt_mul_left (a := 256 ^ k) ?_
    calc
      256 ^ k * 4096 ^ k = (4 ^ (2 * k)) ^ 5 := hdiv1
      _ < (4 * k) ^ 5 * (m ^ (Nat.sqrt m / 3 + 2)) ^ 10 * (432 ^ k) ^ 2 := hB10
      _ = 256 ^ k * (729 ^ k * (4 * k) ^ 5 * (m ^ (Nat.sqrt m / 3 + 2)) ^ 10) := by
          rw [hdiv2]
          ac_rfl
  have h729_split : 729 ^ k = 729 ^ (u ^ 2 / 3) * 729 ^ (k - u ^ 2 / 3) := by
    rw [← pow_add, Nat.add_sub_of_le hu_k]
  have h4096_lt : 4096 ^ (u ^ 2 / 3) <
      729 ^ (u ^ 2 / 3) * (2 * (u + 1) ^ 2) ^ 5 * ((u + 1) ^ 2) ^ (10 * (u / 3 + 2)) := by
    refine Nat.lt_of_mul_lt_mul_right (a := 729 ^ (k - u ^ 2 / 3)) ?_
    calc
      4096 ^ (u ^ 2 / 3) * 729 ^ (k - u ^ 2 / 3)
        ≤ 4096 ^ (u ^ 2 / 3) * 4096 ^ (k - u ^ 2 / 3) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = 4096 ^ k := by rw [← pow_add, Nat.add_sub_of_le hu_k]
      _ < 729 ^ k * (4 * k) ^ 5 * (m ^ (Nat.sqrt m / 3 + 2)) ^ 10 := h4096_k
      _ ≤ 729 ^ k * (2 * (u + 1) ^ 2) ^ 5 * (((u + 1) ^ 2) ^ (u / 3 + 2)) ^ 10 := by
          refine Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4k_le 5))
            (Nat.pow_le_pow_left ?_ 10)
          calc
            m ^ (Nat.sqrt m / 3 + 2)
              ≤ m ^ (u / 3 + 2) := Nat.pow_le_pow_right (by omega) (by omega)
            _ ≤ ((u + 1) ^ 2) ^ (u / 3 + 2) := Nat.pow_le_pow_left (le_of_lt hm_lt) _
      _ = 729 ^ (u ^ 2 / 3) * (2 * (u + 1) ^ 2) ^ 5 *
            ((u + 1) ^ 2) ^ (10 * (u / 3 + 2)) * 729 ^ (k - u ^ 2 / 3) := by
          rw [← pow_mul, mul_comm (u / 3 + 2) 10, h729_split]
          ac_rfl
  exact lt_asymm h4096_lt (ss_r4_asymp hu53)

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
  -- Case 1: `k = 1` or `k = 2`.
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
        have hj1 := (Finset.mem_Icc.mp hj).left
        have hmf := Nat.minFac_prime (by omega : n + j ≠ 1)
        have hgt2 : 2 < (n + j).minFac := by
          have hne2 : (n + j).minFac ≠ 2 := fun h2 => by
            have := h2 ▸ Nat.minFac_dvd (n + j)
            omega
          have := hmf.two_le
          omega
        exact hfrom_mem (n + j).minFac hmf hgt2 ⟨j, hj, Nat.minFac_dvd (n + j)⟩
      rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
      · exact hodd_hit 1 (by decide) (by omega)
      · exact hodd_hit 2 (by decide) (by omega)
    · -- Case 2: `3 ≤ k ≤ 7`.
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
      · -- Case 3: `8 ≤ k ≤ 12`.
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
        · -- Case 4: `13 ≤ k`: prime ladders for bounded `(k, n)`, then Erdős's four regimes.
          by_cases hlad1 : k ≤ 253 ∧ n < 7 * k
          · exact hfrom_Icc (ss_prime_ladder (Or.inl ⟨by omega, hlad1.left, hkn, hlad1.right⟩))
          · by_cases hlad2 : k ≤ 936 ∧ n < 2 * k
            · exact hfrom_Icc (ss_prime_ladder (Or.inr ⟨by omega, hlad2.left, hkn, hlad2.right⟩))
            · by_contra hno
              push Not at hno
              obtain ⟨hA, hB⟩ := choose_bound_A_and_B hk (by omega : k ≤ m) hno
              by_cases hm8k : 8 * k ≤ m
              · by_cases hk2000 : k ≤ 2000
                · exact sylvester_schur_large_m_le_2000 (by omega) hk2000 hm8k hA
                · exact sylvester_schur_large_k_m_ge_8k (by omega) hm8k hA hB
              · by_cases hm3k : 3 * k ≤ m
                · exact sylvester_schur_mid_region (by omega) hm3k (by omega) hB
                · exact sylvester_schur_low_region (by omega) hm2k (by omega) hB

end ErdosRegimes

end Cslib.NumberTheory.SylvesterSchurAndKummer
