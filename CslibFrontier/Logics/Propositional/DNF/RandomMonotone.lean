/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Logics.Propositional.DNF.Monotone
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.DescFactorialExp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# Independent random monotone terms

A uniform table of indices samples the variables of each term independently
with replacement. On an input where the DNF is false, conditioning preserves
the product law across terms. A term with exactly one false occurrence
identifies a sensitive coordinate, even when other variables repeat.

## Main definitions

* `formula` reads a table as a positive DNF.
* `miss` and `near` describe a false term and a term with a unique false occurrence.

## Main results

* `card_miss` and `card_false` count the events of Exercise 4.18(a).
* `card_near` counts one false occurrence in a specified set of coordinates.
* `conditional_product` gives the joint law under conditioning on a false output.
* `central_false_ge` and `conditional_near_ge` give explicit lower bounds.
* `card_pattern` identifies the conditional law of the distinguished indices.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Exercise 4.18, pp. 109–110.
-/

@[expose] public section

namespace Cslib.Logic.PL.DNF.RandomMonotone

open BitString Finset

variable {n w s : ℕ}

/-- Each row is a conjunction of the unnegated variables at its indices. -/
def formula (R : Fin s → Fin w → Fin n) : DNF (Fin n) :=
  List.ofFn fun j => List.ofFn fun k => (R j k, true)

/-- This DNF is monotone by construction. -/
theorem positive (R : Fin s → Fin w → Fin n) : Positive (formula R) := by
  intro t ht l hl
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hl
  rfl

/-- The event `V` of sampling at least one false variable. -/
def miss (w : ℕ) (x : BitString n) : Finset (Fin w → Fin n) :=
  (Fintype.piFinset fun _ : Fin w => {i | x i = true})ᶜ

theorem mem_miss {t : Fin w → Fin n} {x : BitString n} :
    t ∈ miss w x ↔ ¬∀ k, x (t k) = true := by
  simp [miss, Fintype.mem_piFinset]

/-- The formula is false precisely when every row misses. -/
theorem eval_eq_false_iff (R : Fin s → Fin w → Fin n) (x : BitString n) :
    (formula R).eval x = false ↔ ∀ j, R j ∈ miss w x := by
  simp [← Bool.not_eq_true, DNF.eval_eq_true_iff, formula, List.mem_ofFn,
    Term.eval_eq_true_iff, mem_miss]

/-- Of the `n^w` ordered rows, exactly `weight x ^ w` are true. -/
theorem card_miss (w : ℕ) (x : BitString n) : #(miss w x) = n ^ w - weight x ^ w := by
  rw [miss, card_compl, Fintype.card_piFinset_const]
  simp [weight]

/-- Exact numerator of the probability of a false DNF. -/
theorem card_false (w s : ℕ) (x : BitString n) :
    #{R : Fin s → Fin w → Fin n | (formula R).eval x = false} =
      (n ^ w - weight x ^ w) ^ s := by
  rw [← card_miss w x, ← Fintype.card_piFinset_const]
  congr 1
  ext
  simp [Fintype.mem_piFinset, eval_eq_false_iff]

/-- A row with exactly one false position, whose variable belongs to `A`. -/
def near (w : ℕ) (x : BitString n) (A : Finset (Fin n)) : Finset (Fin w → Fin n) :=
  univ.biUnion fun j : Fin w => Fintype.piFinset fun k : Fin w =>
    if k = j then A.filter (fun i => x i = false) else univ.filter fun i => x i = true

theorem mem_near {t : Fin w → Fin n} {x : BitString n} {A : Finset (Fin n)} :
    t ∈ near w x A ↔ ∃ j, t j ∈ A ∧ x (t j) = false ∧ ∀ k, k ≠ j → x (t k) = true := by
  simp only [near, mem_biUnion, mem_univ, true_and, Fintype.mem_piFinset]
  refine exists_congr fun j => ?_
  constructor
  · intro h
    have hj := h j
    simp only [↓reduceIte, mem_filter] at hj
    exact ⟨hj.1, hj.2, fun k hk => by simpa [hk] using h k⟩
  · rintro ⟨ha, hj, h⟩ k
    by_cases hk : k = j
    · subst k
      simp [ha, hj]
    · simp [hk, h k hk]

/-- Each such row is among the misses. -/
theorem near_subset_miss (w : ℕ) (x : BitString n) (A : Finset (Fin n)) :
    near w x A ⊆ miss w x := by
  intro t ht
  obtain ⟨j, _, hj, _⟩ := mem_near.mp ht
  exact mem_miss.mpr fun h => by simpa [hj] using h j

/-- Each false variable occurs with the same multiplicity. -/
theorem card_near (w : ℕ) (x : BitString n) (A : Finset (Fin n)) :
    #(near w x A) = w * (#{i ∈ A | x i = false} * weight x ^ (w - 1)) := by
  unfold near
  rw [card_biUnion]
  · refine Eq.trans (sum_congr rfl fun j _ => ?_) (show
        ∑ _ : Fin w, #{i ∈ A | x i = false} * weight x ^ (w - 1) = _ by simp)
    rw [Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ j)]
    simp only [↓reduceIte]
    congr 1
    have hc : #(univ.erase j) = w - 1 := by simp
    rw [← hc, ← prod_const]
    exact prod_congr rfl fun k hk => by simp [(mem_erase.mp hk).1, weight]
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro t hi hj
    have h := Fintype.mem_piFinset.mp hi i
    have h' := Fintype.mem_piFinset.mp hj i
    simp only [hij, ↓reduceIte, mem_filter, mem_univ, true_and] at h h'
    exact Bool.false_ne_true (h.2.symm.trans h')

/-- Condition on a false output. Even after this conditioning, arbitrary
tests on individual rows are independent. -/
theorem conditional_product (x : BitString n) (E : Fin s → Finset (Fin w → Fin n)) :
    (#{R : Fin s → Fin w → Fin n | (formula R).eval x = false ∧ ∀ j, R j ∈ E j} : ℝ) /
      #{R : Fin s → Fin w → Fin n | (formula R).eval x = false} =
    ∏ j, ((#(miss w x ∩ E j) : ℝ) / #(miss w x)) := by
  have h : ({R : Fin s → Fin w → Fin n | (formula R).eval x = false ∧
      ∀ j, R j ∈ E j} : Finset _) = Fintype.piFinset (fun j => miss w x ∩ E j) := by
    ext
    simp [Fintype.mem_piFinset, eval_eq_false_iff, forall_and]
  rw [h, Fintype.card_piFinset, card_false, ← card_miss, Nat.cast_prod, prod_div_distrib,
    prod_const, card_univ, Fintype.card_fin, Nat.cast_pow]

private theorem central_pow {a : ℝ} (hw : 8 ≤ w) (h : |1 - 2 * a| * w ≤ 2) :
    0 < a ∧ a ≤ 3 / 4 ∧ 1 / 81 ≤ (2 * a) ^ w ∧ (2 * a) ^ w ≤ 9 := by
  have hw' : (8 : ℝ) ≤ w := by exact_mod_cast hw
  have hw0 : 0 < (w : ℝ) := by linarith
  obtain ⟨hl, hu⟩ := abs_le.mp ((le_div_iff₀ hw0).mpr h)
  have hq : 2 / (w : ℝ) ≤ 1 / 4 := (div_le_iff₀ hw0).mpr (by linarith)
  have ha : Real.exp (-(4 / (w : ℝ))) ≤ 2 * a :=
    (Real.exp_neg_le_one_sub_div_two (by positivity)
      ((div_le_one hw0).mpr (by linarith))).trans
        (by linarith [show 4 / (w : ℝ) / 2 = 2 / w by ring])
  have hb : 2 * a ≤ Real.exp (2 / (w : ℝ)) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  have hp : 0 < a := by linarith
  refine ⟨hp, by linarith, ?_, ?_⟩
  · refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le ha w)
    rw [← Real.exp_natCast_mul, mul_neg, mul_div_cancel₀ _ hw0.ne', Real.exp_neg]
    have he : Real.exp 4 ≤ 81 := by
      have h4 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 4
      rw [← Real.exp_natCast_mul] at h4
      norm_num at h4
      exact h4
    exact (one_div_le_one_div_of_le (Real.exp_pos _) he).trans_eq (one_div _)
  · refine (pow_le_pow_left₀ (by positivity) hb w).trans ?_
    rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ hw0.ne']
    have h2 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 2
    rw [← Real.exp_natCast_mul] at h2
    norm_num at h2
    exact h2

/-- On the central band the false-output probability is at least `10⁻⁹`.
Here `a` is the fraction of true variables and `w = √n`, so the band
condition is exactly `|u| ≤ 2` in Exercise 4.18(a). -/
theorem central_false_ge {a : ℝ} (hw : 8 ≤ w) (h : |1 - 2 * a| * w ≤ 2) :
    1 / (10 : ℝ) ^ 9 ≤ (1 - a ^ w) ^ (2 ^ w : ℕ) := by
  obtain ⟨hp, _, _, h9⟩ := central_pow hw h
  rw [mul_pow] at h9
  have h2 : (256 : ℝ) ≤ 2 ^ w := by
    exact le_trans (by norm_num : (256 : ℝ) ≤ 2 ^ 8) (pow_le_pow_right₀ (by norm_num) hw)
  have hsmall : 2 * a ^ w ≤ 1 := by nlinarith [pow_pos hp w]
  have hbase := Real.exp_neg_le_one_sub_div_two (by positivity) hsmall
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hbase
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le hbase (2 ^ w : ℕ))
  rw [← Real.exp_natCast_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine le_trans ?_ (Real.exp_le_exp.mpr (show -(18 : ℝ) ≤ _ by linarith))
  rw [Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (Real.exp_pos _)
  have he := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 18
  rw [← Real.exp_natCast_mul] at he
  norm_num at he ⊢
  linarith

/-- Exact probability of a false formula under uniform sampling with replacement. -/
theorem false_probability (w s : ℕ) (x : BitString n) (hn : 0 < n) :
    (#{R : Fin s → Fin w → Fin n | (formula R).eval x = false} : ℝ) / ((n : ℝ) ^ w) ^ s =
      (1 - ((weight x : ℝ) / n) ^ w) ^ s := by
  rw [card_false, Nat.cast_pow, Nat.cast_sub (Nat.pow_le_pow_left (weight_le_length x) _),
    Nat.cast_pow, Nat.cast_pow, ← div_pow, sub_div, div_self (by positivity), div_pow]

/-- Exercise 4.18(b). On the central band a false row has just one false
occurrence with conditional probability at least `w / (324 · 2^w)`. -/
theorem conditional_near_ge (x : BitString n) (hw : 8 ≤ w)
    (h : |1 - 2 * ((weight x : ℝ) / n)| * w ≤ 2) :
    w / (324 * (2 : ℝ) ^ w) ≤ (#(near w x univ) : ℝ) / #(miss w x) := by
  let a := (weight x : ℝ) / n
  obtain ⟨ha, ha', hp, _⟩ := central_pow hw (a := a) h
  have hn : 0 < n := Nat.pos_of_ne_zero fun hn => by simp [a, hn] at ha
  have hpos : 0 < (n : ℝ) := by positivity
  have hw' : 0 < w := by omega
  have hx : weight x < n := by
    have hlt := (div_lt_one hpos).mp (show a < 1 by linarith)
    exact_mod_cast hlt
  have hm : 0 < #(miss w x) := by
    rw [card_miss]
    exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hx hw'.ne')
  have hle : (#(miss w x) : ℝ) ≤ (n : ℝ) ^ w := by
    rw [card_miss]
    exact_mod_cast Nat.sub_le _ _
  have he : (#(near w x univ) : ℝ) / (n : ℝ) ^ w = w * (1 - a) * a ^ (w - 1) := by
    rw [card_near, card_filter_eq_false_eq_card_sub_weight, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (weight_le_length x), Nat.cast_pow]
    conv_lhs => rhs; rw [← Nat.sub_add_cancel hw', pow_succ]
    unfold a
    rw [div_pow]
    field_simp
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) (by positivity) hle)
  rw [he]
  have hp' : 1 / (81 * (2 : ℝ) ^ w) ≤ a ^ w := by
    rw [mul_pow] at hp
    rw [← div_div, div_le_iff₀' (by positivity)]
    exact hp
  have hpow : a ^ w ≤ a ^ (w - 1) :=
    pow_le_pow_of_le_one ha.le (by linarith) (Nat.sub_le _ _)
  calc
    _ = (w : ℝ) * (1 / 4) * (1 / (81 * 2 ^ w)) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (hp'.trans hpow) (by positivity) (mul_nonneg (by positivity) (by linarith))


/-- Fix exactly which rows have one false occurrence, and prescribe a set
of allowed indices for the false variable of each of those rows. -/
def pattern (w : ℕ) (x : BitString n) (J : Finset (Fin s)) (A : Fin s → Finset (Fin n)) :
    Finset (Fin s → Fin w → Fin n) :=
  Fintype.piFinset fun j =>
    if j ∈ J then near w x (A j) else miss w x \ near w x univ

/-- Exercise 4.18(c). Given the full pattern of rows with one false occurrence
among false formulas, their distinguished indices are independent and uniform
among false coordinates. The count identity also holds for empty events. -/
theorem card_pattern (w : ℕ) (x : BitString n) (J : Finset (Fin s))
    (A : Fin s → Finset (Fin n)) :
    (#(pattern w x J A) : ℝ) = #(pattern w x J (fun _ => univ)) *
      ∏ j ∈ J, ((#{i ∈ A j | x i = false} : ℝ) / #{i | x i = false}) := by
  unfold pattern
  rw [Fintype.card_piFinset, Fintype.card_piFinset, Nat.cast_prod, Nat.cast_prod,
    ← show (∏ j : Fin s, if j ∈ J then ((#{i ∈ A j | x i = false} : ℝ) /
      #{i | x i = false}) else 1) = ∏ j ∈ J, ((#{i ∈ A j | x i = false} : ℝ) /
        #{i | x i = false}) from by rw [← prod_filter]; simp,
    ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases hj : j ∈ J
  · simp only [hj, ↓reduceIte, card_near, Nat.cast_mul]
    by_cases hx : #{i | x i = false} = 0
    · have he : #{i ∈ A j | x i = false} = 0 :=
        Nat.eq_zero_of_le_zero (hx ▸ card_le_card (filter_subset_filter _ (subset_univ (A j))))
      simp [hx, he]
    · have hn : (#{i | x i = false} : ℝ) ≠ 0 := by exact_mod_cast hx
      field_simp
  · simp [hj]


/-- A single false occurrence in one of the rows witnesses sensitivity to
the corresponding variable whenever the whole formula is false. -/
theorem isSensitiveCoord_of_near {R : Fin s → Fin w → Fin n} {x : BitString n}
    (hf : (formula R).eval x = false) {i : Fin n} {j : Fin s} (hj : R j ∈ near w x {i}) :
    IsSensitiveCoord (formula R).eval x i := by
  obtain ⟨k, hi, hx, hk⟩ := mem_near.mp hj
  obtain rfl := mem_singleton.mp hi
  simp only [IsSensitiveCoord, hf, ne_eq, eval_eq_false_iff]
  intro h
  apply mem_miss.mp (h j)
  intro l
  by_cases hl : l = k
  · simp [hl, hx]
  · have hn : R j l ≠ R j k := by
      intro he
      have ht := hk l hl
      simp [he, hx] at ht
    rw [Function.update_of_ne hn]
    exact hk l hl

end Cslib.Logic.PL.DNF.RandomMonotone
