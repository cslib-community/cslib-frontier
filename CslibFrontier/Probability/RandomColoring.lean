/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Random colorings spread small weights evenly

A uniformly random coloring `c : Y → A` of the points of a finite set with `q = |A|` colors gives
each color about its share of any weights `p_y`. If every weight is at most `θ`, the second moment
of the weight of a color is at most `θ ∑ p / q` (the colors of distinct points are independent),
so by Chebyshev's inequality a color receives less than half its share `∑ p / q` with probability
at most `4 θ q / ∑ p` (`Cslib.Probability.Coloring.card_lt_half_le`). Averaging over a weighted
family of weight vectors, each of total at least `1/2`, some coloring gives every color at least
half its share at all but a `8 θ q²` fraction of the family
(`Cslib.Probability.Coloring.exists_coloring`).

This is the hashing step in the proof of [OpenAI2026HamiltonianPermanent, Theorem 5.1]: the
destination label tuples of `r` independent demand steps are colored by a uniformly random hash
into `𝔽₂^k`, and the atoms of conditional probability at most `2^{-3rh/4}` are spread evenly.

## Main results

* `Cslib.Probability.Coloring.card_lt_half_le`: Chebyshev for one color.
* `Cslib.Probability.Coloring.exists_coloring`: a good coloring for a weighted family.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of
  Theorem 5.1][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.Probability.Coloring

variable {Y A : Type} [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A]

/-- The indicator that `c` gives `y` the color `a`. -/
@[expose] def ind (c : Y → A) (y : Y) (a : A) : ℝ := if c y = a then 1 else 0

omit [DecidableEq A] in
/-- The number of colorings, `q^{|Y|}`. -/
theorem sum_one : ∑ _c : Y → A, (1 : ℝ) = ∏ _y : Y, (Fintype.card A : ℝ) := by
  simp [prod_const, card_univ]

/-- **One point**: `q` times the number of colorings giving `y` the color `a` is the number of
colorings. -/
theorem mul_sum_ind (y : Y) (a : A) :
    (Fintype.card A : ℝ) * ∑ c : Y → A, ind c y a = ∑ _c : Y → A, (1 : ℝ) := by
  have h : ∑ c : Y → A, ind c y a =
      ∏ z : Y, ∑ b : A, (if z = y then (if b = a then (1 : ℝ) else 0) else 1) := by
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [Finset.prod_eq_single (a := y) (fun z _ hz => by simp [hz])
      (fun h => absurd (mem_univ y) h)]
    simp [ind]
  rw [h, sum_one, ← mul_prod_erase univ _ (mem_univ y), ← mul_prod_erase univ _ (mem_univ y)]
  simp only [ite_true, sum_ite_eq', mem_univ, one_mul]
  congr 1
  refine prod_congr rfl fun z hz => ?_
  simp [ne_of_mem_erase hz]

/-- **Two points**: `q²` times the number of colorings giving two distinct points the color `a`
is the number of colorings. -/
theorem mul_sum_ind_ind {y y' : Y} (hyy : y ≠ y') (a : A) :
    (Fintype.card A : ℝ) ^ 2 * ∑ c : Y → A, ind c y a * ind c y' a = ∑ _c : Y → A, (1 : ℝ) := by
  have h : ∑ c : Y → A, ind c y a * ind c y' a =
      ∏ z : Y, ∑ b : A, (if z = y ∨ z = y' then (if b = a then (1 : ℝ) else 0) else 1) := by
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [← mul_prod_erase univ _ (mem_univ y), ← mul_prod_erase (univ.erase y) _
      (mem_erase.2 ⟨Ne.symm hyy, mem_univ y'⟩)]
    rw [prod_eq_one fun z hz => by
      rw [mem_erase, mem_erase] at hz
      simp [hz.2.1, hz.1]]
    simp [ind, hyy, Ne.symm hyy]
  rw [h, sum_one, ← mul_prod_erase univ _ (mem_univ y), ← mul_prod_erase univ _ (mem_univ y),
    ← mul_prod_erase (univ.erase y) _ (mem_erase.2 ⟨Ne.symm hyy, mem_univ y'⟩),
    ← mul_prod_erase (univ.erase y) _ (mem_erase.2 ⟨Ne.symm hyy, mem_univ y'⟩)]
  simp only [true_or, or_true, ite_true, sum_ite_eq', mem_univ]
  have hrest : ∏ z ∈ (univ.erase y).erase y', ∑ b : A,
      (if z = y ∨ z = y' then (if b = a then (1 : ℝ) else 0) else 1) =
      ∏ z ∈ (univ.erase y).erase y', (Fintype.card A : ℝ) := by
    refine prod_congr rfl fun z hz => ?_
    rw [mem_erase, mem_erase] at hz
    simp [hz.2.1, hz.1]
  rw [hrest]
  ring

variable (p : Y → ℝ) (a : A)

/-- The weight of the color `a` under `c`. -/
@[expose] def weight (c : Y → A) : ℝ := ∑ y, p y * ind c y a

/-- **The second moment**: the weight of a color deviates from its share `∑ p / q` by at most
`∑ p² / q` in mean square. -/
theorem sum_sq_dev_le [Nonempty A] :
    ∑ c : Y → A, (weight p a c - (∑ y, p y) / Fintype.card A) ^ 2 ≤
      (∑ _c : Y → A, (1 : ℝ)) * ((∑ y, p y ^ 2) / Fintype.card A) := by
  set q : ℝ := ((Fintype.card A : ℕ) : ℝ) with hq
  set N : ℝ := ∑ _c : Y → A, (1 : ℝ) with hN
  have hq0 : 0 < q := by rw [hq]; exact_mod_cast Fintype.card_pos
  have h1 : ∑ c : Y → A, weight p a c = (∑ y, p y) * N / q := by
    simp only [weight]
    rw [sum_comm]
    simp only [← mul_sum]
    rw [sum_mul, sum_div]
    refine sum_congr rfl fun y _ => ?_
    rw [eq_div_iff hq0.ne', mul_assoc, mul_comm _ q, mul_sum_ind]
  have hind2 : ∀ (c : Y → A) (y : Y), ind c y a * ind c y a = ind c y a := fun c y => by
    simp only [ind]; split_ifs <;> norm_num
  have hS : ∀ y y', ∑ c : Y → A, ind c y a * ind c y' a =
      if y = y' then N / q else N / q ^ 2 := by
    intro y y'
    split_ifs with hyy
    · subst hyy
      simp only [hind2]
      have h := mul_sum_ind (Y := Y) y a
      rw [← hq, ← hN] at h
      rw [eq_div_iff hq0.ne', mul_comm]
      exact h
    · have h := mul_sum_ind_ind (Y := Y) hyy a
      rw [← hq, ← hN] at h
      rw [eq_div_iff (by positivity), mul_comm]
      exact h
  have h2 : ∑ c : Y → A, weight p a c ^ 2 =
      (∑ y, p y ^ 2) * N / q + ((∑ y, p y) ^ 2 - ∑ y, p y ^ 2) * N / q ^ 2 := by
    have e1 : ∀ c : Y → A, weight p a c ^ 2 =
        ∑ y, ∑ y', p y * p y' * (ind c y a * ind c y' a) := by
      intro c
      rw [weight, sq, sum_mul_sum]
      exact sum_congr rfl fun y _ => sum_congr rfl fun y' _ => by ring
    rw [sum_congr rfl fun c _ => e1 c, sum_comm]
    have e2 : ∀ y, ∑ c : Y → A, ∑ y', p y * p y' * (ind c y a * ind c y' a) =
        p y ^ 2 * (N / q - N / q ^ 2) + p y * (∑ y', p y') * (N / q ^ 2) := by
      intro y
      rw [sum_comm]
      simp only [← mul_sum, hS]
      have : ∀ y', p y * p y' * (if y = y' then N / q else N / q ^ 2) =
          p y * p y' * (N / q ^ 2) + (if y = y' then p y * p y' * (N / q - N / q ^ 2) else 0) := by
        intro y'
        split_ifs <;> ring
      simp only [this, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← sum_mul, ← mul_sum]
      ring
    simp only [e2, sum_add_distrib, ← sum_mul, sq]
    field_simp
    ring
  have hexp : ∑ c : Y → A, (weight p a c - (∑ y, p y) / q) ^ 2 =
      ∑ c : Y → A, weight p a c ^ 2 - 2 * ((∑ y, p y) / q) * ∑ c : Y → A, weight p a c +
        N * ((∑ y, p y) / q) ^ 2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum]
    rw [hN, sum_mul]
    ring_nf
  rw [hexp, h1, h2]
  have hp2 : 0 ≤ (∑ y, p y ^ 2) * N / q ^ 2 := by
    have : 0 ≤ ∑ y, p y ^ 2 := sum_nonneg fun y _ => sq_nonneg _
    have hN0 : 0 ≤ N := sum_nonneg fun _ _ => zero_le_one
    positivity
  have key : (∑ y, p y ^ 2) * N / q + ((∑ y, p y) ^ 2 - ∑ y, p y ^ 2) * N / q ^ 2 -
      2 * ((∑ y, p y) / q) * ((∑ y, p y) * N / q) + N * ((∑ y, p y) / q) ^ 2 =
      N * ((∑ y, p y ^ 2) / q) - (∑ y, p y ^ 2) * N / q ^ 2 := by
    field_simp
    ring
  rw [key]
  linarith

/-- **Chebyshev for one color**: for weights in `[0, θ]` with positive total, the colorings giving
`a` less than half its share are at most a `4 θ q / ∑ p` fraction. -/
theorem card_lt_half_le [Nonempty A] (hp0 : ∀ y, 0 ≤ p y) {θ : ℝ} (hpθ : ∀ y, p y ≤ θ)
    (hpos : 0 < ∑ y, p y) :
    ∑ c : Y → A, (if weight p a c < (∑ y, p y) / (2 * Fintype.card A) then (1 : ℝ) else 0) ≤
      (∑ _c : Y → A, (1 : ℝ)) * (4 * θ * Fintype.card A / ∑ y, p y) := by
  set q : ℝ := ((Fintype.card A : ℕ) : ℝ) with hq
  set s := ∑ y, p y with hs
  have hq0 : 0 < q := by rw [hq]; exact_mod_cast Fintype.card_pos
  have hdev := sum_sq_dev_le p a
  rw [← hq, ← hs] at hdev
  have hp2 : ∑ y, p y ^ 2 ≤ θ * s := by
    rw [hs, mul_sum]
    exact sum_le_sum fun y _ => by nlinarith [hp0 y, hpθ y]
  have hpt : ∀ c : Y → A, (if weight p a c < s / (2 * q) then (1 : ℝ) else 0) * (s / (2 * q)) ^ 2 ≤
      (weight p a c - s / q) ^ 2 := by
    intro c
    split_ifs with h
    · have h0 : 0 ≤ weight p a c := sum_nonneg fun y _ => mul_nonneg (hp0 y) (by
        simp only [ind]; split_ifs <;> norm_num)
      have : s / (2 * q) ≤ s / q - weight p a c := by
        have : s / q = 2 * (s / (2 * q)) := by field_simp
        linarith
      have hpos' : 0 ≤ s / (2 * q) := by positivity
      nlinarith
    · rw [zero_mul]; exact sq_nonneg _
  have hsum := sum_le_sum fun c (_ : c ∈ univ) => hpt c
  rw [← sum_mul] at hsum
  have hN0 : 0 ≤ ∑ _c : Y → A, (1 : ℝ) := sum_nonneg fun _ _ => zero_le_one
  have hfrac : (s / (2 * q)) ^ 2 * (4 * θ * q / s) = θ * s / q := by
    field_simp
    ring
  have hsq : 0 < (s / (2 * q)) ^ 2 := by positivity
  have h3 : (∑ c : Y → A, if weight p a c < s / (2 * q) then (1 : ℝ) else 0) * (s / (2 * q)) ^ 2 ≤
      ((∑ _c : Y → A, (1 : ℝ)) * (4 * θ * q / s)) * (s / (2 * q)) ^ 2 := by
    calc _ ≤ _ := hsum
      _ ≤ (∑ _c : Y → A, (1 : ℝ)) * ((∑ y, p y ^ 2) / q) := hdev
      _ ≤ (∑ _c : Y → A, (1 : ℝ)) * (θ * s / q) := by gcongr
      _ = _ := by rw [mul_assoc, mul_comm (4 * θ * q / s), hfrac]
  exact le_of_mul_le_mul_right h3 hsq

omit [DecidableEq Y] in
/-- **A good coloring for a weighted family**: for weight vectors `p u` in `[0, θ]` of totals at
least `1/2` on `U₀`, some coloring gives every color at least half its share at all but a
`8 θ q²` fraction (by weight `π`) of `U₀`. -/
theorem exists_coloring [Nonempty A] {U : Type} (π : U → ℝ) (hπ : ∀ u, 0 ≤ π u)
    (p : U → Y → ℝ) (hp0 : ∀ u y, 0 ≤ p u y) {θ : ℝ} (hθ : 0 ≤ θ) (hpθ : ∀ u y, p u y ≤ θ)
    (U₀ : Finset U) (hs : ∀ u ∈ U₀, 1 / 2 ≤ ∑ y, p u y) :
    ∃ c : Y → A, ∑ u ∈ U₀, π u * (if ∃ a, weight (p u) a c <
        (∑ y, p u y) / (2 * Fintype.card A) then 1 else 0) ≤
      8 * θ * (Fintype.card A : ℝ) ^ 2 * ∑ u ∈ U₀, π u := by
  classical
  set q : ℝ := ((Fintype.card A : ℕ) : ℝ) with hq
  set N : ℝ := ∑ _c : Y → A, (1 : ℝ) with hN
  have hq0 : 0 < q := by rw [hq]; exact_mod_cast Fintype.card_pos
  have hN0 : 0 < N := by
    rw [hN, sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast Fintype.card_pos
  have hcard : (Fintype.card A : ℝ) = ∑ _a : A, (1 : ℝ) := by simp
  -- For each member, the colorings failing some color.
  have hu : ∀ u ∈ U₀, ∑ c : Y → A, (if ∃ a, weight (p u) a c <
      (∑ y, p u y) / (2 * Fintype.card A) then (1 : ℝ) else 0) ≤ N * (8 * θ * q ^ 2) := by
    intro u hu
    have hspos : 0 < ∑ y, p u y := by linarith [hs u hu]
    calc ∑ c : Y → A, (if ∃ a, weight (p u) a c <
          (∑ y, p u y) / (2 * Fintype.card A) then (1 : ℝ) else 0)
        ≤ ∑ c : Y → A, ∑ a : A, (if weight (p u) a c <
          (∑ y, p u y) / (2 * Fintype.card A) then (1 : ℝ) else 0) := by
          refine sum_le_sum fun c _ => ?_
          split_ifs with h
          · obtain ⟨a, ha⟩ := h
            exact (single_le_sum (f := fun a => if weight (p u) a c <
              (∑ y, p u y) / (2 * Fintype.card A) then (1 : ℝ) else 0)
              (fun a _ => by split_ifs <;> norm_num) (mem_univ a)).trans_eq' (by simp [ha])
          · exact sum_nonneg fun a _ => by split_ifs <;> norm_num
      _ = ∑ a : A, ∑ c : Y → A, (if weight (p u) a c <
          (∑ y, p u y) / (2 * Fintype.card A) then (1 : ℝ) else 0) := sum_comm
      _ ≤ ∑ _a : A, N * (4 * θ * q / ∑ y, p u y) :=
          sum_le_sum fun a _ => card_lt_half_le (p u) a (hp0 u) (hpθ u) hspos
      _ = q * (N * (4 * θ * q / ∑ y, p u y)) := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ N * (8 * θ * q ^ 2) := by
          have h1 : 4 * θ * q / ∑ y, p u y ≤ 8 * θ * q := by
            rw [div_le_iff₀ hspos]
            nlinarith [hs u hu, mul_nonneg hθ hq0.le]
          have := mul_le_mul_of_nonneg_left h1 hN0.le
          nlinarith [mul_le_mul_of_nonneg_left this hq0.le]
  -- Average over the colorings.
  have havg : ∑ c : Y → A, ∑ u ∈ U₀, π u * (if ∃ a, weight (p u) a c <
      (∑ y, p u y) / (2 * Fintype.card A) then (1 : ℝ) else 0) ≤
      ∑ _c : Y → A, 8 * θ * q ^ 2 * ∑ u ∈ U₀, π u := by
    rw [sum_comm]
    calc ∑ u ∈ U₀, ∑ c : Y → A, π u * (if ∃ a, weight (p u) a c <
          (∑ y, p u y) / (2 * Fintype.card A) then (1 : ℝ) else 0)
        ≤ ∑ u ∈ U₀, π u * (N * (8 * θ * q ^ 2)) := sum_le_sum fun u hu' => by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hu u hu') (hπ u)
      _ = _ := by
          rw [← sum_mul]
          simp only [hN, sum_const, card_univ, nsmul_eq_mul, mul_one]
          ring
  obtain ⟨c, -, hc⟩ := exists_le_of_sum_le univ_nonempty havg
  exact ⟨c, hc⟩

end Cslib.Probability.Coloring
