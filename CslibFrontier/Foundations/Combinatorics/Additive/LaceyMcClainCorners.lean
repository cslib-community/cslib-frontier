/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Additive.Corner.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Explicit all-prime corners bounds on `𝔽_pⁿ × 𝔽_pⁿ`

This module proves explicit-constant upper bounds on corner-free subsets of
`(Fin n → ZMod p) × (Fin n → ZMod p)` uniformly for every prime `p ≥ 2`, together with a pure-`ℕ`
threshold and two reusable combinatorial lemmas: an all-`k ≥ 4` sign-quadrant box-norm
sub-rectangle density increment and a finite-set Bhattacharyya inequality.

## Literature context and scope

* M. T. Lacey and W. McClain (*Online J. Anal. Comb.* 2 (2007), #2) prove the asymptotic bound
  `|A| = O(4ⁿ log log n / log n)` on `𝔽₂ⁿ × 𝔽₂ⁿ` (for `p = 2` only, with no `2 / 3` exponent).
* The all-prime uniformity (`∀ p.Prime`), the box-norm-free `+2⁻¹¹ α²` sub-rectangle density
  increment, the all-prime Bhattacharyya hyperplane regularizer, and all explicit constants
  (`2²¹`, `2²²`) proved here are original to this formalization.
* Stronger asymptotic upper bounds are known in the literature: M. Jaber, Y. P. Liu, S. Lovett,
  A. Ostuni, and M. Sawhney (*FOCS 2025*) establish `|G|² exp(-(log |G|)^Ω(1))`, which is not
  claimed here.

## Main results

All corner-freeness hypotheses use Mathlib's canonical `IsCornerFree` from
`Mathlib.Combinatorics.Additive.Corner.Defs`.

* `Cslib.Combinatorics.Additive.exists_subrect_density_increment`: universal all-`k ≥ 4`
  sign-quadrant box-norm sub-rectangle increment `α + (c₀ / 16) · α^(k - 3)`.
* `Cslib.Combinatorics.Additive.avg_le_one_sub_sq_div_eight_of_l1_sq`: universal finite-set
  Bhattacharyya inequality `(1 / |S|) ∑ a q ≤ 1 - v² / 8` from `L¹` deviation of `a²` from `1`.
* `Cslib.Combinatorics.Additive.logb_lt_laceyMcClain_of_isCornerFree`: all-prime explicit
  threshold `log₂ n < 2²¹ · α₀⁻¹ · log₂ (1 / α₀)` for corner-free `A ⊆ (Fin n → ZMod p)²`.
* `Cslib.Combinatorics.Additive.lt_two_pow_laceyMcClain_of_isCornerFree`: pure-`ℕ` all-prime
  threshold `n < 2 ^ (2 ^ 21 * q * Nat.clog 2 q)` for corner-free `A ⊆ (Fin n → ZMod p)²`
  with `p ^ (2 * n) ≤ q * A.card`.
* `Cslib.Combinatorics.Additive.card_le_laceyMcClain_of_isCornerFree`: all-prime exponent-`1`
  bound `|A| ≤ 2²² · p^(2n) · (log₂ (log₂ n) / log₂ n)` for `n ≥ 4`.
-/

public section

namespace Cslib.Combinatorics.Additive

open Finset
open scoped BigOperators

/-! ### Section 1: Universal all-`k ≥ 4` sign-quadrant box-norm sub-rectangle increment -/

private lemma card_filter_rect_eq_sum {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (A : Finset (X × Y)) (B₁' : Finset X) (B₂' : Finset Y) :
    ((A.filter fun p => p.1 ∈ B₁' ∧ p.2 ∈ B₂').card : ℝ) =
      ∑ x ∈ B₁', ∑ y ∈ B₂', if (x, y) ∈ A then (1 : ℝ) else 0 := by
  have hEq : (A.filter fun p => p.1 ∈ B₁' ∧ p.2 ∈ B₂') = (B₁' ×ˢ B₂').filter (· ∈ A) := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_product, and_comm]
  rw [hEq, card_filter, Nat.cast_sum, sum_product]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
    split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero]

private lemma box4_exact_identity {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {B₁ : Finset X} {B₂ : Finset Y} (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty)
    {A : Finset (X × Y)} (hsub : A ⊆ B₁ ×ˢ B₂) :
    let m₁ : ℝ := (B₁.card : ℝ)
    let m₂ : ℝ := (B₂.card : ℝ)
    let α : ℝ := (A.card : ℝ) / (m₁ * m₂)
    let a : X → Y → ℝ := fun x y => if (x, y) ∈ A then (1 : ℝ) else 0
    let f : X → Y → ℝ := fun x y => a x y - α
    let r : X → ℝ := fun x => (∑ y ∈ B₂, a x y) / m₂ - α
    let c : Y → ℝ := fun y => (∑ x ∈ B₁, a x y) / m₁ - α
    (∑ x₀ ∈ B₁, ∑ x ∈ B₁, ∑ y₀ ∈ B₂, ∑ y ∈ B₂,
      f x₀ y₀ * f x₀ y * f x y₀ * f x y) / (m₁ ^ 2 * m₂ ^ 2) =
    (∑ x₀ ∈ B₁, ∑ y₀ ∈ B₂, a x₀ y₀ *
      (∑ x ∈ B₁, ∑ y ∈ B₂, a x y₀ * a x₀ y * f x y)) / (m₁ ^ 2 * m₂ ^ 2) -
    α ^ 2 * ((∑ x ∈ B₁, r x ^ 2) / m₁ + (∑ y ∈ B₂, c y ^ 2) / m₂) -
    3 * α * ((∑ x ∈ B₁, ∑ y ∈ B₂, a x y * r x * c y) / (m₁ * m₂)) := by
  intro m₁ m₂ α a f r c
  have hm₁ : 0 < m₁ := Nat.cast_pos.mpr hB₁.card_pos
  have hm₂ : 0 < m₂ := Nat.cast_pos.mpr hB₂.card_pos
  have hA_sum : ∑ x ∈ B₁, ∑ y ∈ B₂, a x y = α * m₁ * m₂ := by
    have hfil : (A.filter fun p => p.1 ∈ B₁ ∧ p.2 ∈ B₂) = A :=
      filter_true_of_mem fun p hp => mem_product.mp (hsub hp)
    rw [← card_filter_rect_eq_sum A B₁ B₂, hfil]
    dsimp only [α]
    field_simp [hm₁.ne', hm₂.ne']
  have hfy : ∀ x, ∑ y ∈ B₂, f x y = m₂ * r x := fun x => by
    dsimp only [f, r]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    have hm₂' : (B₂.card : ℝ) ≠ 0 := hm₂.ne'
    dsimp only [m₂]
    field_simp [hm₂']
  have hfx : ∀ y, ∑ x ∈ B₁, f x y = m₁ * c y := fun y => by
    dsimp only [f, c]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    have hm₁' : (B₁.card : ℝ) ≠ 0 := hm₁.ne'
    dsimp only [m₁]
    field_simp [hm₁']
  have hay : ∀ x, ∑ y ∈ B₂, a x y = m₂ * (α + r x) := fun x => by
    dsimp only [r]
    field_simp [hm₂.ne']
    ring
  have hax : ∀ y, ∑ x ∈ B₁, a x y = m₁ * (α + c y) := fun y => by
    dsimp only [c]
    field_simp [hm₁.ne']
    ring
  have hr0 : ∑ x ∈ B₁, r x = 0 := by
    dsimp only [r]
    rw [sum_sub_distrib, ← sum_div, hA_sum, sum_const, nsmul_eq_mul]
    have hm₂' : m₂ ≠ 0 := hm₂.ne'
    dsimp only [m₁]
    field_simp [hm₂']
    ring
  have hc0 : ∑ y ∈ B₂, c y = 0 := by
    dsimp only [c]
    rw [sum_sub_distrib, ← sum_div, sum_comm, hA_sum, sum_const, nsmul_eq_mul]
    have hm₁' : m₁ ≠ 0 := hm₁.ne'
    dsimp only [m₂]
    field_simp [hm₁']
    ring
  have hfrc : ∑ x ∈ B₁, ∑ y ∈ B₂, f x y * r x * c y =
      ∑ x ∈ B₁, ∑ y ∈ B₂, a x y * r x * c y := by
    have hdiff : ∑ x ∈ B₁, ∑ y ∈ B₂, (a x y * r x * c y - f x y * r x * c y) = 0 := by
      have hpt : ∀ x y, a x y * r x * c y - f x y * r x * c y = α * r x * c y := fun x y => by
        dsimp only [f]; ring
      simp_rw [hpt, ← mul_sum, hc0, mul_zero, sum_const_zero]
    simp_rw [sum_sub_distrib] at hdiff
    linarith
  have hsum_ac_c : ∑ y ∈ B₂, (∑ x ∈ B₁, a x y) * c y = m₁ * ∑ y ∈ B₂, c y ^ 2 := by
    calc ∑ y ∈ B₂, (∑ x ∈ B₁, a x y) * c y
        = ∑ y ∈ B₂, (m₁ * α * c y + m₁ * c y ^ 2) :=
          sum_congr rfl fun y _ => by rw [hax y]; ring
      _ = m₁ * α * (∑ y ∈ B₂, c y) + m₁ * ∑ y ∈ B₂, c y ^ 2 := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ = m₁ * ∑ y ∈ B₂, c y ^ 2 := by rw [hc0]; ring
  -- Three-step telescoping: replace each of the first three `f` factors by `a - α`
  let S : (X → Y → ℝ) → (X → Y → ℝ) → (X → Y → ℝ) → ℝ := fun g₁ g₂ g₃ =>
    ∑ x₀ ∈ B₁, ∑ x ∈ B₁, ∑ y₀ ∈ B₂, ∑ y ∈ B₂, g₁ x₀ y₀ * g₂ x₀ y * g₃ x y₀ * f x y
  have hstep1 : S f f f = S a f f - α * S (fun _ _ => 1) f f := by
    dsimp only [S]
    have hpt : ∀ x₀ x y₀ y, f x₀ y₀ * f x₀ y * f x y₀ * f x y =
        a x₀ y₀ * f x₀ y * f x y₀ * f x y - α * (1 * f x₀ y * f x y₀ * f x y) := by
      intro x₀ x y₀ y; dsimp only [f]; ring
    simp_rw [hpt, sum_sub_distrib, ← mul_sum]
  have hstep2 : S a f f = S a a f - α * S a (fun _ _ => 1) f := by
    dsimp only [S]
    have hpt : ∀ x₀ x y₀ y, a x₀ y₀ * f x₀ y * f x y₀ * f x y =
        a x₀ y₀ * a x₀ y * f x y₀ * f x y - α * (a x₀ y₀ * 1 * f x y₀ * f x y) := by
      intro x₀ x y₀ y; dsimp only [f]; ring
    simp_rw [hpt, sum_sub_distrib, ← mul_sum]
  have hstep3 : S a a f = S a a a - α * S a a (fun _ _ => 1) := by
    dsimp only [S]
    have hpt : ∀ x₀ x y₀ y, a x₀ y₀ * a x₀ y * f x y₀ * f x y =
        a x₀ y₀ * a x₀ y * a x y₀ * f x y - α * (a x₀ y₀ * a x₀ y * 1 * f x y) := by
      intro x₀ x y₀ y; dsimp only [f]; ring
    simp_rw [hpt, sum_sub_distrib, ← mul_sum]
  have hE1 : S (fun _ _ => 1) f f = m₁ * m₂ * ∑ x ∈ B₁, ∑ y ∈ B₂, a x y * r x * c y := by
    dsimp only [S]
    calc ∑ x₀ ∈ B₁, ∑ x ∈ B₁, ∑ y₀ ∈ B₂, ∑ y ∈ B₂, 1 * f x₀ y * f x y₀ * f x y
        = ∑ x ∈ B₁, ∑ x₀ ∈ B₁, ∑ y ∈ B₂, ∑ y₀ ∈ B₂, f x₀ y * f x y₀ * f x y := by
          rw [sum_comm]
          exact sum_congr rfl fun x _ => sum_congr rfl fun x₀ _ => by
            rw [sum_comm]
            exact sum_congr rfl fun y _ => sum_congr rfl fun y₀ _ => by ring
      _ = ∑ x ∈ B₁, ∑ y ∈ B₂, (∑ x₀ ∈ B₁, f x₀ y) * (∑ y₀ ∈ B₂, f x y₀) * f x y := by
          refine sum_congr rfl fun x _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun y _ => ?_
          calc ∑ x₀ ∈ B₁, ∑ y₀ ∈ B₂, f x₀ y * f x y₀ * f x y
              = ∑ x₀ ∈ B₁, f x₀ y * ((∑ y₀ ∈ B₂, f x y₀) * f x y) :=
                sum_congr rfl fun x₀ _ => by
                  rw [sum_mul, mul_sum]
                  exact sum_congr rfl fun y₀ _ => by ring
            _ = (∑ x₀ ∈ B₁, f x₀ y) * (∑ y₀ ∈ B₂, f x y₀) * f x y := by
                rw [← sum_mul, mul_assoc]
      _ = m₁ * m₂ * ∑ x ∈ B₁, ∑ y ∈ B₂, f x y * r x * c y := by
          simp_rw [hfx, hfy, mul_sum]
          exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
      _ = _ := by rw [hfrc]
  have hE2 : S a (fun _ _ => 1) f =
      α * m₁ * m₂ ^ 2 * (∑ x ∈ B₁, r x ^ 2) +
        m₁ * m₂ * ∑ x ∈ B₁, ∑ y ∈ B₂, a x y * r x * c y := by
    dsimp only [S]
    calc ∑ x₀ ∈ B₁, ∑ x ∈ B₁, ∑ y₀ ∈ B₂, ∑ y ∈ B₂, a x₀ y₀ * 1 * f x y₀ * f x y
        = ∑ x ∈ B₁, ∑ y₀ ∈ B₂, (∑ x₀ ∈ B₁, a x₀ y₀) * f x y₀ * (∑ y ∈ B₂, f x y) := by
          rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun y₀ _ => ?_
          calc ∑ x₀ ∈ B₁, ∑ y ∈ B₂, a x₀ y₀ * 1 * f x y₀ * f x y
              = ∑ x₀ ∈ B₁, a x₀ y₀ * f x y₀ * (∑ y ∈ B₂, f x y) :=
                sum_congr rfl fun x₀ _ => by
                  rw [mul_sum]
                  exact sum_congr rfl fun y _ => by ring
            _ = _ := by rw [← sum_mul, ← sum_mul]
      _ = ∑ x ∈ B₁, ∑ y₀ ∈ B₂, (α * m₁ * m₂ * (r x * f x y₀) +
            m₁ * m₂ * (f x y₀ * r x * c y₀)) :=
          sum_congr rfl fun x _ => sum_congr rfl fun y₀ _ => by
            rw [hax y₀, hfy x]; ring
      _ = α * m₁ * m₂ * (∑ x ∈ B₁, r x * (∑ y₀ ∈ B₂, f x y₀)) +
            m₁ * m₂ * (∑ x ∈ B₁, ∑ y₀ ∈ B₂, f x y₀ * r x * c y₀) := by
          simp_rw [sum_add_distrib, ← mul_sum]
      _ = _ := by
          rw [hfrc]
          simp_rw [hfy]
          have h1 : ∑ x ∈ B₁, r x * (m₂ * r x) = m₂ * ∑ x ∈ B₁, r x ^ 2 := by
            rw [mul_sum]
            exact sum_congr rfl fun x _ => by ring
          rw [h1]
          ring
  have hE3 : S a a (fun _ _ => 1) =
      α * m₁ ^ 2 * m₂ * (∑ y ∈ B₂, c y ^ 2) +
        m₁ * m₂ * ∑ x ∈ B₁, ∑ y ∈ B₂, a x y * r x * c y := by
    dsimp only [S]
    calc ∑ x₀ ∈ B₁, ∑ x ∈ B₁, ∑ y₀ ∈ B₂, ∑ y ∈ B₂, a x₀ y₀ * a x₀ y * 1 * f x y
        = ∑ x₀ ∈ B₁, ∑ y ∈ B₂, (∑ y₀ ∈ B₂, a x₀ y₀) * a x₀ y * (∑ x ∈ B₁, f x y) := by
          refine sum_congr rfl fun x₀ _ => ?_
          calc ∑ x ∈ B₁, ∑ y₀ ∈ B₂, ∑ y ∈ B₂, a x₀ y₀ * a x₀ y * 1 * f x y
              = ∑ y ∈ B₂, ∑ y₀ ∈ B₂, ∑ x ∈ B₁, a x₀ y₀ * a x₀ y * f x y := by
                rw [sum_comm]
                calc ∑ y₀ ∈ B₂, ∑ x ∈ B₁, ∑ y ∈ B₂, a x₀ y₀ * a x₀ y * 1 * f x y
                    = ∑ y₀ ∈ B₂, ∑ y ∈ B₂, ∑ x ∈ B₁, a x₀ y₀ * a x₀ y * f x y :=
                      sum_congr rfl fun y₀ _ => by
                        rw [sum_comm]
                        exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring
                  _ = _ := sum_comm
            _ = _ := sum_congr rfl fun y _ => by
                simp_rw [← mul_sum, ← sum_mul]
      _ = ∑ x₀ ∈ B₁, ∑ y ∈ B₂, (α * m₁ * m₂ * (a x₀ y * c y) +
            m₁ * m₂ * (a x₀ y * r x₀ * c y)) :=
          sum_congr rfl fun x₀ _ => sum_congr rfl fun y _ => by
            rw [hay x₀, hfx y]; ring
      _ = α * m₁ * m₂ * (∑ y ∈ B₂, (∑ x₀ ∈ B₁, a x₀ y) * c y) +
            m₁ * m₂ * (∑ x₀ ∈ B₁, ∑ y ∈ B₂, a x₀ y * r x₀ * c y) := by
          simp_rw [sum_add_distrib, ← mul_sum]
          congr 2
          rw [sum_comm]
          exact sum_congr rfl fun y _ => (sum_mul _ _ _).symm
      _ = _ := by rw [hsum_ac_c]; ring
  have hM : S a a a =
      ∑ x₀ ∈ B₁, ∑ y₀ ∈ B₂, a x₀ y₀ * (∑ x ∈ B₁, ∑ y ∈ B₂, a x y₀ * a x₀ y * f x y) := by
    dsimp only [S]
    refine sum_congr rfl fun x₀ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y₀ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by ring
  have hS_eq : S f f f =
      (∑ x₀ ∈ B₁, ∑ y₀ ∈ B₂, a x₀ y₀ * (∑ x ∈ B₁, ∑ y ∈ B₂, a x y₀ * a x₀ y * f x y)) -
      α ^ 2 * m₁ * m₂ * (m₂ * (∑ x ∈ B₁, r x ^ 2) + m₁ * (∑ y ∈ B₂, c y ^ 2)) -
      3 * α * m₁ * m₂ * (∑ x ∈ B₁, ∑ y ∈ B₂, a x y * r x * c y) := by
    rw [hstep1, hstep2, hstep3, hM, hE1, hE2, hE3]
    ring
  change S f f f / (m₁ ^ 2 * m₂ ^ 2) = _
  rw [hS_eq]
  field_simp [hm₁.ne', hm₂.ne']

private lemma box4_mixed_and_weight_bounds {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {B₁ : Finset X} {B₂ : Finset Y} (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty)
    {A : Finset (X × Y)} (hsub : A ⊆ B₁ ×ˢ B₂) (hA : A.Nonempty)
    {k : ℕ} (hk : 4 ≤ k) {c₀ : ℝ} (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1)
    (hbox :
      let α : ℝ := (A.card : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ))
      let f : X → Y → ℝ := fun x y => (if (x, y) ∈ A then (1 : ℝ) else 0) - α
      c₀ * α ^ k ≤ (∑ x ∈ B₁, ∑ x' ∈ B₁, ∑ y ∈ B₂, ∑ y' ∈ B₂,
        f x y * f x y' * f x' y * f x' y') / ((B₁.card : ℝ) ^ 2 * (B₂.card : ℝ) ^ 2))
    (hPr :
      let α : ℝ := (A.card : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ))
      let r : X → ℝ := fun x =>
        (∑ y ∈ B₂, if (x, y) ∈ A then (1 : ℝ) else 0) / (B₂.card : ℝ) - α
      ((B₁.filter fun x => (c₀ / 16) * α ^ (k - 3) < r x).card : ℝ) <
        (c₀ / 32) * α ^ (k - 1) * (B₁.card : ℝ))
    (hPc :
      let α : ℝ := (A.card : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ))
      let c : Y → ℝ := fun y =>
        (∑ x ∈ B₁, if (x, y) ∈ A then (1 : ℝ) else 0) / (B₁.card : ℝ) - α
      ((B₂.filter fun y => (c₀ / 16) * α ^ (k - 3) < c y).card : ℝ) <
        (c₀ / 32) * α ^ (k - 1) * (B₂.card : ℝ)) :
    let m₁ : ℝ := (B₁.card : ℝ)
    let m₂ : ℝ := (B₂.card : ℝ)
    let α : ℝ := (A.card : ℝ) / (m₁ * m₂)
    let a : X → Y → ℝ := fun x y => if (x, y) ∈ A then (1 : ℝ) else 0
    let f : X → Y → ℝ := fun x y => a x y - α
    let d₁ : X → ℝ := fun x => (∑ y ∈ B₂, a x y) / m₂
    let d₂ : Y → ℝ := fun y => (∑ x ∈ B₁, a x y) / m₁
    (5 / 8 : ℝ) * c₀ * α ^ k <
      (∑ x₀ ∈ B₁, ∑ y₀ ∈ B₂, a x₀ y₀ *
        (∑ x ∈ B₁, ∑ y ∈ B₂, a x y₀ * a x₀ y * f x y)) / (m₁ ^ 2 * m₂ ^ 2) ∧
    (∑ x₀ ∈ B₁, ∑ y₀ ∈ B₂, a x₀ y₀ * d₁ x₀ * d₂ y₀) / (m₁ * m₂) < 2 * α ^ 3 := by
  classical
  intro m₁ m₂ α a f d₁ d₂
  dsimp only at hbox hPr hPc
  have hm₁ : 0 < m₁ := Nat.cast_pos.mpr hB₁.card_pos
  have hm₂ : 0 < m₂ := Nat.cast_pos.mpr hB₂.card_pos
  have hα_pos : 0 < α := div_pos (Nat.cast_pos.mpr hA.card_pos) (mul_pos hm₁ hm₂)
  have hα_le : α ≤ 1 := by
    refine (div_le_one (mul_pos hm₁ hm₂)).mpr ?_
    have hle := card_le_card hsub
    rw [card_product] at hle
    dsimp only [m₁, m₂]
    exact_mod_cast hle
  let r : X → ℝ := fun x => d₁ x - α
  let c : Y → ℝ := fun y => d₂ y - α
  let δ₀ : ℝ := (c₀ / 16) * α ^ (k - 3)
  let θ : ℝ := (c₀ / 32) * α ^ (k - 1)
  have hδ₀_pos : 0 < δ₀ := by positivity
  have ha_01 : ∀ x y, 0 ≤ a x y ∧ a x y ≤ 1 := fun x y => by
    dsimp only [a]; split_ifs <;> norm_num
  have hd₁_01 : ∀ x, 0 ≤ d₁ x ∧ d₁ x ≤ 1 := fun x => by
    constructor
    · exact div_nonneg (sum_nonneg fun y _ => (ha_01 x y).1) hm₂.le
    · refine (div_le_one hm₂).mpr ?_
      calc ∑ y ∈ B₂, a x y ≤ ∑ _y ∈ B₂, (1 : ℝ) := sum_le_sum fun y _ => (ha_01 x y).2
        _ = m₂ := by simp only [sum_const, nsmul_eq_mul, mul_one, m₂]
  have hd₂_01 : ∀ y, 0 ≤ d₂ y ∧ d₂ y ≤ 1 := fun y => by
    constructor
    · exact div_nonneg (sum_nonneg fun x _ => (ha_01 x y).1) hm₁.le
    · refine (div_le_one hm₁).mpr ?_
      calc ∑ x ∈ B₁, a x y ≤ ∑ _x ∈ B₁, (1 : ℝ) := sum_le_sum fun x _ => (ha_01 x y).2
        _ = m₁ := by simp only [sum_const, nsmul_eq_mul, mul_one, m₁]
  let Pr : Finset X := B₁.filter fun x => δ₀ < r x
  let Pc : Finset Y := B₂.filter fun y => δ₀ < c y
  have hPr_div : (Pr.card : ℝ) / m₁ < θ := (div_lt_iff₀ hm₁).mpr hPr
  have hPc_div : (Pc.card : ℝ) / m₂ < θ := (div_lt_iff₀ hm₂).mpr hPc
  have hA_sum : ∑ x ∈ B₁, ∑ y ∈ B₂, a x y = α * m₁ * m₂ := by
    have hfil : (A.filter fun p => p.1 ∈ B₁ ∧ p.2 ∈ B₂) = A :=
      filter_true_of_mem fun p hp => mem_product.mp (hsub hp)
    rw [← card_filter_rect_eq_sum A B₁ B₂, hfil]
    dsimp only [α, m₁, m₂]
    field_simp [hm₁.ne', hm₂.ne']
  have hPr_sum : (∑ x ∈ B₁, ∑ _y ∈ B₂, if x ∈ Pr then (1 : ℝ) else 0) = (Pr.card : ℝ) * m₂ := by
    have h1 : ∀ x ∈ B₁, (∑ _y ∈ B₂, if x ∈ Pr then (1 : ℝ) else 0) =
        (if x ∈ Pr then (1 : ℝ) else 0) * m₂ := fun x _ => by rw [sum_const, nsmul_eq_mul]; ring
    rw [sum_congr rfl h1, ← sum_mul, sum_boole,
      show B₁.filter (· ∈ Pr) = Pr by ext x; simp only [mem_filter, Pr, and_self_left]]
  have hPc_sum : (∑ _x ∈ B₁, ∑ y ∈ B₂, if y ∈ Pc then (1 : ℝ) else 0) = m₁ * (Pc.card : ℝ) := by
    rw [sum_comm]
    have h1 : ∀ y ∈ B₂, (∑ _x ∈ B₁, if y ∈ Pc then (1 : ℝ) else 0) =
        m₁ * (if y ∈ Pc then (1 : ℝ) else 0) := fun y _ => by rw [sum_const, nsmul_eq_mul]
    rw [sum_congr rfl h1, ← mul_sum, sum_boole,
      show B₂.filter (· ∈ Pc) = Pc by ext y; simp only [mem_filter, Pc, and_self_left]]
  constructor
  · have hpow_k2 : α ^ (k - 1) ≤ α ^ (k - 2) := by
      have hk1 : k - 1 = (k - 2) + 1 := by omega
      rw [hk1, pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hα_pos.le _) hα_le
    have hθ_le_k2 : θ ≤ (c₀ / 32) * α ^ (k - 2) :=
      mul_le_mul_of_nonneg_left hpow_k2 (by positivity)
    have hα_k2_split : α ^ (k - 2) * α ^ 2 = α ^ k := by
      rw [← pow_add, show k - 2 + 2 = k by omega]
    have harc_pt : ∀ x ∈ B₁, ∀ y ∈ B₂,
        -(a x y * r x * c y) ≤
          α * ((if x ∈ Pr then (1 : ℝ) else 0) + (if y ∈ Pc then (1 : ℝ) else 0) +
            δ₀ * a x y) := by
      intro x hx y hy
      by_cases hxy : (x, y) ∈ A
      · have hax : a x y = 1 := ite_eq_left hxy
        rw [hax, one_mul, mul_one]
        have hr_lb : -α ≤ r x := by dsimp only [r]; linarith only [(hd₁_01 x).1]
        have hr_ub : r x ≤ 1 := by dsimp only [r]; linarith only [(hd₁_01 x).2, hα_pos]
        have hc_lb : -α ≤ c y := by dsimp only [c]; linarith only [(hd₂_01 y).1]
        have hc_ub : c y ≤ 1 := by dsimp only [c]; linarith only [(hd₂_01 y).2, hα_pos]
        have h1 : (0 : ℝ) ≤ if x ∈ Pr then 1 else 0 := by split_ifs <;> norm_num
        have h2 : (0 : ℝ) ≤ if y ∈ Pc then 1 else 0 := by split_ifs <;> norm_num
        rcases le_or_gt (r x) 0 with hr0 | hr0
        · rcases le_or_gt (c y) 0 with hc0 | hc0
          · have hnn : 0 ≤ r x * c y := mul_nonneg_of_nonpos_of_nonpos hr0 hc0
            nlinarith only [hnn, hα_pos, hδ₀_pos, h1, h2]
          · by_cases hyP : y ∈ Pc
            · rw [ite_eq_left hyP]
              have hbound : -(r x * c y) ≤ α * 1 := by
                have h3 : -r x ≤ α := by linarith only [hr_lb]
                have h4 := mul_le_mul h3 hc_ub hc0.le hα_pos.le
                linarith only [h4]
              nlinarith only [hbound, hα_pos, hδ₀_pos, h1]
            · have hcy_le : c y ≤ δ₀ := le_of_not_gt fun h => hyP (mem_filter.mpr ⟨hy, h⟩)
              have hbound : -(r x * c y) ≤ α * δ₀ := by
                have h3 : -r x ≤ α := by linarith only [hr_lb]
                have h4 := mul_le_mul h3 hcy_le hc0.le hα_pos.le
                linarith only [h4]
              nlinarith only [hbound, hα_pos, h1, h2]
        · rcases le_or_gt (c y) 0 with hc0 | hc0
          · by_cases hxP : x ∈ Pr
            · rw [ite_eq_left hxP]
              have hbound : -(r x * c y) ≤ α * 1 := by
                have h3 : -c y ≤ α := by linarith only [hc_lb]
                have h4 := mul_le_mul hr_ub h3 (by linarith only [hc0]) zero_le_one
                linarith only [h4]
              nlinarith only [hbound, hα_pos, hδ₀_pos, h2]
            · have hrx_le : r x ≤ δ₀ := le_of_not_gt fun h => hxP (mem_filter.mpr ⟨hx, h⟩)
              have hbound : -(r x * c y) ≤ α * δ₀ := by
                have h3 : -c y ≤ α := by linarith only [hc_lb]
                have h4 := mul_le_mul hrx_le h3 (by linarith only [hc0]) hδ₀_pos.le
                linarith only [h4]
              nlinarith only [hbound, hα_pos, h1, h2]
          · have hnn : 0 ≤ r x * c y := mul_nonneg hr0.le hc0.le
            nlinarith only [hnn, hα_pos, hδ₀_pos, h1, h2]
      · have hax : a x y = 0 := ite_eq_right hxy
        rw [hax]
        have h1 : (0 : ℝ) ≤ if x ∈ Pr then 1 else 0 := by split_ifs <;> norm_num
        have h2 : (0 : ℝ) ≤ if y ∈ Pc then 1 else 0 := by split_ifs <;> norm_num
        nlinarith only [hα_pos, h1, h2]
    have hmix_lt : -(3 * α * ((∑ x ∈ B₁, ∑ y ∈ B₂, a x y * r x * c y) / (m₁ * m₂))) <
        (3 / 8 : ℝ) * c₀ * α ^ k := by
      have hsum_le : -(∑ x ∈ B₁, ∑ y ∈ B₂, a x y * r x * c y) ≤
          α * ((Pr.card : ℝ) * m₂ + m₁ * (Pc.card : ℝ) + δ₀ * (α * m₁ * m₂)) := by
        calc -(∑ x ∈ B₁, ∑ y ∈ B₂, a x y * r x * c y)
            = ∑ x ∈ B₁, ∑ y ∈ B₂, -(a x y * r x * c y) := by simp only [← sum_neg_distrib]
          _ ≤ ∑ x ∈ B₁, ∑ y ∈ B₂,
                α * ((if x ∈ Pr then (1 : ℝ) else 0) + (if y ∈ Pc then (1 : ℝ) else 0) +
                  δ₀ * a x y) :=
              sum_le_sum fun x hx => sum_le_sum fun y hy => harc_pt x hx y hy
          _ = α * ((Pr.card : ℝ) * m₂ + m₁ * (Pc.card : ℝ) + δ₀ * (α * m₁ * m₂)) := by
              simp_rw [← mul_sum, sum_add_distrib, ← mul_sum]
              rw [hPr_sum, hPc_sum, hA_sum]
      have hdiv_le : -((∑ x ∈ B₁, ∑ y ∈ B₂, a x y * r x * c y) / (m₁ * m₂)) ≤
          α * ((Pr.card : ℝ) / m₁ + (Pc.card : ℝ) / m₂ + δ₀ * α) := by
        rw [← neg_div]
        refine (div_le_iff₀ (mul_pos hm₁ hm₂)).mpr ?_
        have hEq : α * ((Pr.card : ℝ) / m₁ + (Pc.card : ℝ) / m₂ + δ₀ * α) * (m₁ * m₂) =
            α * ((Pr.card : ℝ) * m₂ + m₁ * (Pc.card : ℝ) + δ₀ * (α * m₁ * m₂)) := by
          field_simp [hm₁.ne', hm₂.ne']
        linarith only [hsum_le, hEq]
      have hδ₀_α : δ₀ * α = (c₀ / 16) * α ^ (k - 2) := by
        dsimp only [δ₀]
        rw [mul_assoc, ← pow_succ, show k - 3 + 1 = k - 2 by omega]
      have hbr : (Pr.card : ℝ) / m₁ + (Pc.card : ℝ) / m₂ + δ₀ * α < (c₀ / 8) * α ^ (k - 2) := by
        linarith only [hPr_div, hPc_div, hθ_le_k2, hδ₀_α]
      have hmul := mul_lt_mul_of_pos_left hbr (show 0 < 3 * α * α by positivity)
      have hmul1 : -(3 * α * ((∑ x ∈ B₁, ∑ y ∈ B₂, a x y * r x * c y) / (m₁ * m₂))) ≤
          3 * α * α * ((Pr.card : ℝ) / m₁ + (Pc.card : ℝ) / m₂ + δ₀ * α) := by
        have h1 := mul_le_mul_of_nonneg_left hdiv_le (show 0 ≤ 3 * α by positivity)
        linarith only [h1]
      have hrhs : 3 * α * α * ((c₀ / 8) * α ^ (k - 2)) = (3 / 8 : ℝ) * c₀ * α ^ k := by
        calc 3 * α * α * ((c₀ / 8) * α ^ (k - 2))
            = (3 / 8 : ℝ) * c₀ * (α ^ (k - 2) * α ^ 2) := by ring
          _ = (3 / 8 : ℝ) * c₀ * α ^ k := by rw [hα_k2_split]
      linarith only [hmul, hmul1, hrhs]
    have hid := box4_exact_identity hB₁ hB₂ hsub
    dsimp only at hid
    let M : ℝ := (∑ x₀ ∈ B₁, ∑ y₀ ∈ B₂, a x₀ y₀ *
      (∑ x ∈ B₁, ∑ y ∈ B₂, a x y₀ * a x₀ y * f x y)) / (m₁ ^ 2 * m₂ ^ 2)
    let V : ℝ := α ^ 2 * ((∑ x ∈ B₁, r x ^ 2) / m₁ + (∑ y ∈ B₂, c y ^ 2) / m₂)
    let Xmix : ℝ := 3 * α * ((∑ x ∈ B₁, ∑ y ∈ B₂, a x y * r x * c y) / (m₁ * m₂))
    have hbox' : c₀ * α ^ k ≤ M - V - Xmix := hbox.trans_eq hid
    have hvar_nn : 0 ≤ V := mul_nonneg (sq_nonneg _)
      (add_nonneg (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hm₁.le)
        (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hm₂.le))
    have hmix' : -Xmix < (3 / 8 : ℝ) * c₀ * α ^ k := hmix_lt
    linarith only [hbox', hvar_nn, hmix']
  · have hW_pt : ∀ x ∈ B₁, ∀ y ∈ B₂,
        a x y * d₁ x * d₂ y ≤
          a x y * (α + δ₀) ^ 2 + (if x ∈ Pr then (1 : ℝ) else 0) +
            (if y ∈ Pc then (1 : ℝ) else 0) := by
      intro x hx y hy
      have h1 : (0 : ℝ) ≤ if x ∈ Pr then 1 else 0 := by split_ifs <;> norm_num
      have h2 : (0 : ℝ) ≤ if y ∈ Pc then 1 else 0 := by split_ifs <;> norm_num
      have ha_nn := (ha_01 x y).1
      have ha_le := (ha_01 x y).2
      have hd1_nn := (hd₁_01 x).1
      have hd1_le := (hd₁_01 x).2
      have hd2_nn := (hd₂_01 y).1
      have hd2_le := (hd₂_01 y).2
      have hprod1 : a x y * d₁ x * d₂ y ≤ 1 := by
        have hp1 : a x y * d₁ x ≤ 1 := (mul_le_of_le_one_left hd1_nn ha_le).trans hd1_le
        exact (mul_le_of_le_one_left hd2_nn hp1).trans hd2_le
      have hsq_nn : 0 ≤ a x y * (α + δ₀) ^ 2 := mul_nonneg ha_nn (sq_nonneg _)
      by_cases hxP : x ∈ Pr
      · rw [ite_eq_left hxP]; linarith only [hprod1, hsq_nn, h2]
      · by_cases hyP : y ∈ Pc
        · rw [ite_eq_left hyP]; linarith only [hprod1, hsq_nn, h1]
        · have hd1_ub : d₁ x ≤ α + δ₀ := by
            have : r x ≤ δ₀ := le_of_not_gt fun h => hxP (mem_filter.mpr ⟨hx, h⟩)
            dsimp only [r] at this; linarith only [this]
          have hd2_ub : d₂ y ≤ α + δ₀ := by
            have : c y ≤ δ₀ := le_of_not_gt fun h => hyP (mem_filter.mpr ⟨hy, h⟩)
            dsimp only [c] at this; linarith only [this]
          have hprod : d₁ x * d₂ y ≤ (α + δ₀) ^ 2 := by
            rw [sq]
            exact mul_le_mul hd1_ub hd2_ub hd2_nn (by linarith only [hα_pos, hδ₀_pos])
          have hmul : a x y * d₁ x * d₂ y ≤ a x y * (α + δ₀) ^ 2 := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod ha_nn
          linarith only [hmul, h1, h2]
    have hW_le : (∑ x₀ ∈ B₁, ∑ y₀ ∈ B₂, a x₀ y₀ * d₁ x₀ * d₂ y₀) / (m₁ * m₂) ≤
        α * (α + δ₀) ^ 2 + (Pr.card : ℝ) / m₁ + (Pc.card : ℝ) / m₂ := by
      refine (div_le_iff₀ (mul_pos hm₁ hm₂)).mpr ?_
      have hsum_le : ∑ x ∈ B₁, ∑ y ∈ B₂, a x y * d₁ x * d₂ y ≤
          (α * m₁ * m₂) * (α + δ₀) ^ 2 + (Pr.card : ℝ) * m₂ + m₁ * (Pc.card : ℝ) := by
        calc ∑ x ∈ B₁, ∑ y ∈ B₂, a x y * d₁ x * d₂ y
            ≤ ∑ x ∈ B₁, ∑ y ∈ B₂, (a x y * (α + δ₀) ^ 2 +
                (if x ∈ Pr then (1 : ℝ) else 0) + (if y ∈ Pc then (1 : ℝ) else 0)) :=
              sum_le_sum fun x hx => sum_le_sum fun y hy => hW_pt x hx y hy
          _ = (α * m₁ * m₂) * (α + δ₀) ^ 2 + (Pr.card : ℝ) * m₂ + m₁ * (Pc.card : ℝ) := by
              simp_rw [sum_add_distrib, ← sum_mul]
              rw [hA_sum, hPr_sum, hPc_sum]
      have hEq : (α * (α + δ₀) ^ 2 + (Pr.card : ℝ) / m₁ + (Pc.card : ℝ) / m₂) * (m₁ * m₂) =
          (α * m₁ * m₂) * (α + δ₀) ^ 2 + (Pr.card : ℝ) * m₂ + m₁ * (Pc.card : ℝ) := by
        field_simp [hm₁.ne', hm₂.ne']
      linarith only [hsum_le, hEq]
    have hδ₀_le : δ₀ ≤ (1 / 16 : ℝ) * α := by
      dsimp only [δ₀]
      have hp : α ^ (k - 3) ≤ α := by
        simpa only [pow_one] using
          pow_le_pow_of_le_one hα_pos.le hα_le (show 1 ≤ k - 3 by omega)
      exact mul_le_mul (by linarith only [hc₀_le]) hp (pow_nonneg hα_pos.le _) (by norm_num)
    have hθ_le : θ ≤ (1 / 32 : ℝ) * α ^ 3 := by
      dsimp only [θ]
      have hp : α ^ (k - 1) ≤ α ^ 3 :=
        pow_le_pow_of_le_one hα_pos.le hα_le (show 3 ≤ k - 1 by omega)
      exact mul_le_mul (by linarith only [hc₀_le]) hp (pow_nonneg hα_pos.le _) (by norm_num)
    have hsq_le : (α + δ₀) ^ 2 ≤ ((17 / 16 : ℝ) * α) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hα_pos, hδ₀_pos]) (by linarith only [hδ₀_le]) 2
    have hterm1 : α * (α + δ₀) ^ 2 ≤ (289 / 256 : ℝ) * α ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hsq_le hα_pos.le
      have h2 : α * ((17 / 16 : ℝ) * α) ^ 2 = (289 / 256 : ℝ) * α ^ 3 := by ring
      linarith only [h1, h2]
    have hα3_pos : 0 < α ^ 3 := pow_pos hα_pos 3
    linarith only [hW_le, hterm1, hPr_div, hPc_div, hθ_le, hα3_pos]

/-- Universal all-`k ≥ 4` sign-quadrant box-norm sub-rectangle density increment: if the
normalized box norm of `1_A - α` on `B₁ × B₂` is at least `c₀ · α ^ k`, then some nonempty
sub-rectangle `B₁' × B₂'` has strictly larger density `> α + (c₀ / 16) · α ^ (k - 3)` and
relative size at least `(c₀ / 32) · α ^ (k - 1)`. -/
theorem exists_subrect_density_increment {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {B₁ : Finset X} {B₂ : Finset Y} (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty)
    {A : Finset (X × Y)} (hsub : A ⊆ B₁ ×ˢ B₂) (hA : A.Nonempty)
    {k : ℕ} (hk : 4 ≤ k) {c₀ : ℝ} (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1)
    (hbox :
      let α : ℝ := (A.card : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ))
      let f : X → Y → ℝ := fun x y => (if (x, y) ∈ A then (1 : ℝ) else 0) - α
      c₀ * α ^ k ≤ (∑ x ∈ B₁, ∑ x' ∈ B₁, ∑ y ∈ B₂, ∑ y' ∈ B₂,
        f x y * f x y' * f x' y * f x' y') / ((B₁.card : ℝ) ^ 2 * (B₂.card : ℝ) ^ 2)) :
    let α : ℝ := (A.card : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ))
    ∃ (B₁' : Finset X) (B₂' : Finset Y),
      B₁' ⊆ B₁ ∧ B₂' ⊆ B₂ ∧ B₁'.Nonempty ∧ B₂'.Nonempty ∧
      α + (c₀ / 16) * α ^ (k - 3) <
        ((A.filter fun p => p.1 ∈ B₁' ∧ p.2 ∈ B₂').card : ℝ) /
          ((B₁'.card : ℝ) * (B₂'.card : ℝ)) ∧
      (c₀ / 32) * α ^ (k - 1) ≤
        ((B₁'.card : ℝ) * (B₂'.card : ℝ)) / ((B₁.card : ℝ) * (B₂.card : ℝ)) := by
  classical
  intro α
  set m₁ : ℝ := (B₁.card : ℝ)
  set m₂ : ℝ := (B₂.card : ℝ)
  have hm₁ : 0 < m₁ := Nat.cast_pos.mpr hB₁.card_pos
  have hm₂ : 0 < m₂ := Nat.cast_pos.mpr hB₂.card_pos
  have hα_pos : 0 < α := div_pos (Nat.cast_pos.mpr hA.card_pos) (mul_pos hm₁ hm₂)
  set a : X → Y → ℝ := fun x y => if (x, y) ∈ A then (1 : ℝ) else 0
  set f : X → Y → ℝ := fun x y => a x y - α
  set d₁ : X → ℝ := fun x => (∑ y ∈ B₂, a x y) / m₂
  set d₂ : Y → ℝ := fun y => (∑ x ∈ B₁, a x y) / m₁
  set r : X → ℝ := fun x => d₁ x - α
  set c : Y → ℝ := fun y => d₂ y - α
  set δ₀ : ℝ := (c₀ / 16) * α ^ (k - 3)
  set θ : ℝ := (c₀ / 32) * α ^ (k - 1)
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hθ_pos : 0 < θ := by positivity
  have ha_01 : ∀ x y, 0 ≤ a x y ∧ a x y ≤ 1 := fun x y => by
    dsimp only [a]; split_ifs <;> norm_num
  have hd₁_01 : ∀ x, 0 ≤ d₁ x := fun x =>
    div_nonneg (sum_nonneg fun y _ => (ha_01 x y).1) hm₂.le
  have hd₂_01 : ∀ y, 0 ≤ d₂ y := fun y =>
    div_nonneg (sum_nonneg fun x _ => (ha_01 x y).1) hm₁.le
  set Pr : Finset X := B₁.filter fun x => δ₀ < r x
  set Pc : Finset Y := B₂.filter fun y => δ₀ < c y
  by_cases hPr : θ * m₁ ≤ (Pr.card : ℝ)
  · have hPr_ne : Pr.Nonempty := by
      have hpos : (0 : ℝ) < (Pr.card : ℝ) := lt_of_lt_of_le (mul_pos hθ_pos hm₁) hPr
      exact card_pos.mp (Nat.cast_pos.mp hpos)
    refine ⟨Pr, B₂, filter_subset _ _, Subset.rfl, hPr_ne, hB₂, ?_, ?_⟩
    · rw [card_filter_rect_eq_sum]
      have hPr_pos : (0 : ℝ) < (Pr.card : ℝ) := Nat.cast_pos.mpr hPr_ne.card_pos
      rw [lt_div_iff₀ (mul_pos hPr_pos hm₂)]
      calc (α + δ₀) * ((Pr.card : ℝ) * m₂)
          = ∑ _x ∈ Pr, (α + δ₀) * m₂ := by rw [sum_const, nsmul_eq_mul]; ring
        _ < ∑ x ∈ Pr, ∑ y ∈ B₂, a x y := sum_lt_sum_of_nonempty hPr_ne fun x hx => by
            have hrx : δ₀ < d₁ x - α := (mem_filter.mp hx).2
            exact (lt_div_iff₀ hm₂).mp (by linarith only [hrx])
    · rw [mul_div_mul_right _ _ hm₂.ne']
      exact (le_div_iff₀ hm₁).mpr hPr
  · by_cases hPc : θ * m₂ ≤ (Pc.card : ℝ)
    · have hPc_ne : Pc.Nonempty := by
        have hpos : (0 : ℝ) < (Pc.card : ℝ) := lt_of_lt_of_le (mul_pos hθ_pos hm₂) hPc
        exact card_pos.mp (Nat.cast_pos.mp hpos)
      refine ⟨B₁, Pc, Subset.rfl, filter_subset _ _, hB₁, hPc_ne, ?_, ?_⟩
      · rw [card_filter_rect_eq_sum, sum_comm]
        have hPc_pos : (0 : ℝ) < (Pc.card : ℝ) := Nat.cast_pos.mpr hPc_ne.card_pos
        rw [lt_div_iff₀ (mul_pos hm₁ hPc_pos)]
        calc (α + δ₀) * (m₁ * (Pc.card : ℝ))
            = ∑ _y ∈ Pc, (α + δ₀) * m₁ := by rw [sum_const, nsmul_eq_mul]; ring
          _ < ∑ y ∈ Pc, ∑ x ∈ B₁, a x y := sum_lt_sum_of_nonempty hPc_ne fun y hy => by
              have hcy : δ₀ < d₂ y - α := (mem_filter.mp hy).2
              exact (lt_div_iff₀ hm₁).mp (by linarith only [hcy])
      · rw [mul_div_mul_left _ _ hm₁.ne']
        exact (le_div_iff₀ hm₂).mpr hPc
    · push Not at hPr hPc
      obtain ⟨hM_gt, hW_lt⟩ := box4_mixed_and_weight_bounds hB₁ hB₂ hsub hA hk hc₀_pos hc₀_le
        hbox hPr hPc
      have hA_sum : ∑ x ∈ B₁, ∑ y ∈ B₂, a x y = α * m₁ * m₂ := by
        have hfil : (A.filter fun p => p.1 ∈ B₁ ∧ p.2 ∈ B₂) = A :=
          filter_true_of_mem fun p hp => mem_product.mp (hsub hp)
        rw [← card_filter_rect_eq_sum A B₁ B₂, hfil]
        dsimp only [α, m₁, m₂]
        have hm1' : (B₁.card : ℝ) ≠ 0 := hm₁.ne'
        have hm2' : (B₂.card : ℝ) ≠ 0 := hm₂.ne'
        field_simp [hm1', hm2']
      have hα_k_split : α ^ (k - 3) * α ^ 3 = α ^ k := by
        rw [← pow_add, show k - 3 + 3 = k by omega]
      have hα_k1_split : α ^ (k - 1) * α = α ^ k := by
        rw [← pow_succ, show k - 1 + 1 = k by omega]
      let M : ℝ := (∑ x₀ ∈ B₁, ∑ y₀ ∈ B₂, a x₀ y₀ *
        (∑ x ∈ B₁, ∑ y ∈ B₂, a x y₀ * a x₀ y * f x y)) / (m₁ ^ 2 * m₂ ^ 2)
      let W : ℝ := (∑ x₀ ∈ B₁, ∑ y₀ ∈ B₂, a x₀ y₀ * d₁ x₀ * d₂ y₀) / (m₁ * m₂)
      have hMW_gt : (1 / 2 : ℝ) * c₀ * α ^ k < M - δ₀ * W := by
        have hδW : δ₀ * W < (1 / 8 : ℝ) * c₀ * α ^ k := by
          have h1 : δ₀ * W < δ₀ * (2 * α ^ 3) := mul_lt_mul_of_pos_left hW_lt hδ₀_pos
          have h2 : δ₀ * (2 * α ^ 3) = (1 / 8 : ℝ) * c₀ * α ^ k := by
            dsimp only [δ₀]
            calc c₀ / 16 * α ^ (k - 3) * (2 * α ^ 3)
                = (1 / 8 : ℝ) * c₀ * (α ^ (k - 3) * α ^ 3) := by ring
              _ = (1 / 8 : ℝ) * c₀ * α ^ k := by rw [hα_k_split]
          linarith only [h1, h2]
        linarith only [hM_gt, hδW]
      let G : X → Y → ℝ := fun x₀ y₀ =>
        (∑ x ∈ B₁, ∑ y ∈ B₂, a x y₀ * a x₀ y * f x y) / (m₁ * m₂)
      have hMW_eq : M - δ₀ * W =
          (∑ x₀ ∈ B₁, ∑ y₀ ∈ B₂, a x₀ y₀ * (G x₀ y₀ - δ₀ * (d₁ x₀ * d₂ y₀))) / (m₁ * m₂) := by
        dsimp only [M, W, G]
        have hM_rw : (∑ x₀ ∈ B₁, ∑ y₀ ∈ B₂, a x₀ y₀ *
            (∑ x ∈ B₁, ∑ y ∈ B₂, a x y₀ * a x₀ y * f x y)) / (m₁ ^ 2 * m₂ ^ 2) =
            (∑ x₀ ∈ B₁, ∑ y₀ ∈ B₂, a x₀ y₀ *
              ((∑ x ∈ B₁, ∑ y ∈ B₂, a x y₀ * a x₀ y * f x y) / (m₁ * m₂))) / (m₁ * m₂) := by
          simp_rw [← mul_div_assoc, ← sum_div, div_div]
          ring_nf
        rw [hM_rw, ← mul_div_assoc δ₀, ← sub_div, mul_sum]
        congr 1
        simp_rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun x₀ _ => sum_congr rfl fun y₀ _ => by ring
      have hG_le : ∀ x₀ ∈ B₁, ∀ y₀ ∈ B₂, G x₀ y₀ ≤ d₁ x₀ * d₂ y₀ := by
        intro x₀ _ y₀ _
        dsimp only [G, d₁, d₂]
        have hnum : ∑ x ∈ B₁, ∑ y ∈ B₂, a x y₀ * a x₀ y * f x y ≤
            (∑ x ∈ B₁, a x y₀) * (∑ y ∈ B₂, a x₀ y) := by
          rw [sum_mul]
          refine sum_le_sum fun x _ => ?_
          rw [mul_sum]
          refine sum_le_sum fun y _ => ?_
          have hf_le : f x y ≤ 1 := by dsimp only [f]; linarith only [(ha_01 x y).2, hα_pos]
          have hnn : 0 ≤ a x y₀ * a x₀ y := mul_nonneg (ha_01 x y₀).1 (ha_01 x₀ y).1
          exact mul_le_of_le_one_right hnn hf_le
        rw [div_mul_div_comm, mul_comm m₂ m₁, mul_comm (∑ y ∈ B₂, a x₀ y)]
        exact div_le_div_of_nonneg_right hnum (mul_pos hm₁ hm₂).le
      have hexists : ∃ x₀ ∈ B₁, ∃ y₀ ∈ B₂,
          (x₀, y₀) ∈ A ∧ θ ≤ d₁ x₀ * d₂ y₀ ∧ δ₀ * (d₁ x₀ * d₂ y₀) < G x₀ y₀ := by
        by_contra hnone
        push Not at hnone
        have hle : M - δ₀ * W ≤ α * θ := by
          rw [hMW_eq]
          have hterm : ∀ x₀ ∈ B₁, ∀ y₀ ∈ B₂,
              a x₀ y₀ * (G x₀ y₀ - δ₀ * (d₁ x₀ * d₂ y₀)) ≤ a x₀ y₀ * θ := by
            intro x₀ hx₀ y₀ hy₀
            by_cases hxy : (x₀, y₀) ∈ A
            · have hax : a x₀ y₀ = 1 := ite_eq_left hxy
              rw [hax, one_mul, one_mul]
              by_cases hsz : θ ≤ d₁ x₀ * d₂ y₀
              · have hleG := hnone x₀ hx₀ y₀ hy₀ hxy hsz
                linarith only [hleG, hθ_pos]
              · push Not at hsz
                have h1 := hG_le x₀ hx₀ y₀ hy₀
                have hnn : 0 ≤ δ₀ * (d₁ x₀ * d₂ y₀) :=
                  mul_nonneg hδ₀_pos.le (mul_nonneg (hd₁_01 x₀) (hd₂_01 y₀))
                linarith only [hsz, h1, hnn]
            · rw [show a x₀ y₀ = 0 from ite_eq_right hxy, zero_mul, zero_mul]
          calc (∑ x₀ ∈ B₁, ∑ y₀ ∈ B₂, a x₀ y₀ * (G x₀ y₀ - δ₀ * (d₁ x₀ * d₂ y₀))) / (m₁ * m₂)
              ≤ (∑ x₀ ∈ B₁, ∑ y₀ ∈ B₂, a x₀ y₀ * θ) / (m₁ * m₂) :=
                div_le_div_of_nonneg_right (sum_le_sum fun x₀ hx₀ => sum_le_sum fun y₀ hy₀ =>
                  hterm x₀ hx₀ y₀ hy₀) (mul_pos hm₁ hm₂).le
            _ = α * θ := by
                simp_rw [← sum_mul]
                rw [hA_sum]
                field_simp [hm₁.ne', hm₂.ne']
        have hαθ : α * θ = (c₀ / 32) * α ^ k := by
          dsimp only [θ]
          calc α * (c₀ / 32 * α ^ (k - 1)) = (c₀ / 32) * (α ^ (k - 1) * α) := by ring
            _ = (c₀ / 32) * α ^ k := by rw [hα_k1_split]
        have hck_pos : 0 < c₀ * α ^ k := mul_pos hc₀_pos (pow_pos hα_pos k)
        linarith only [hMW_gt, hle, hαθ, hck_pos]
      obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀, hsz, hG_gt⟩ := hexists
      set B₁' : Finset X := B₁.filter fun x => (x, y₀) ∈ A
      set B₂' : Finset Y := B₂.filter fun y => (x₀, y) ∈ A
      have hB₁'_ne : B₁'.Nonempty := ⟨x₀, mem_filter.mpr ⟨hx₀, hxy₀⟩⟩
      have hB₂'_ne : B₂'.Nonempty := ⟨y₀, mem_filter.mpr ⟨hy₀, hxy₀⟩⟩
      have hB₁'_card : (B₁'.card : ℝ) = m₁ * d₂ y₀ := by
        dsimp only [B₁', d₂, a]
        rw [card_filter, Nat.cast_sum, mul_div_cancel₀ _ hm₁.ne']
        exact sum_congr rfl fun x _ => by split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero]
      have hB₂'_card : (B₂'.card : ℝ) = m₂ * d₁ x₀ := by
        dsimp only [B₂', d₁, a]
        rw [card_filter, Nat.cast_sum, mul_div_cancel₀ _ hm₂.ne']
        exact sum_congr rfl fun y _ => by split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero]
      have hprod_eq : ((B₁'.card : ℝ) * (B₂'.card : ℝ)) / (m₁ * m₂) = d₁ x₀ * d₂ y₀ := by
        rw [hB₁'_card, hB₂'_card]
        field_simp [hm₁.ne', hm₂.ne']
      refine ⟨B₁', B₂', filter_subset _ _, filter_subset _ _, hB₁'_ne, hB₂'_ne, ?_, ?_⟩
      · have hG_eq : G x₀ y₀ =
            (((A.filter fun p => p.1 ∈ B₁' ∧ p.2 ∈ B₂').card : ℝ) -
              α * ((B₁'.card : ℝ) * (B₂'.card : ℝ))) / (m₁ * m₂) := by
          dsimp only [G]
          congr 1
          have hsum_eq : ∑ x ∈ B₁, ∑ y ∈ B₂, a x y₀ * a x₀ y * f x y =
              ∑ x ∈ B₁', ∑ y ∈ B₂', f x y := by
            calc ∑ x ∈ B₁, ∑ y ∈ B₂, a x y₀ * a x₀ y * f x y
                = ∑ x ∈ B₁, if (x, y₀) ∈ A then
                    ∑ y ∈ B₂, if (x₀, y) ∈ A then f x y else 0 else 0 := by
                  refine sum_congr rfl fun x _ => ?_
                  by_cases hx : (x, y₀) ∈ A
                  · rw [ite_eq_left hx]
                    refine sum_congr rfl fun y _ => ?_
                    dsimp only [a]; rw [ite_eq_left hx]; split_ifs <;> ring
                  · rw [ite_eq_right hx]
                    exact sum_eq_zero fun y _ => by dsimp only [a]; rw [ite_eq_right hx]; ring
              _ = ∑ x ∈ B₁', ∑ y ∈ B₂', f x y := by
                  rw [← sum_filter]
                  exact sum_congr rfl fun x _ => (sum_filter _ _).symm
          rw [hsum_eq, card_filter_rect_eq_sum]
          dsimp only [f]
          simp_rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
          ring
        rw [hG_eq, ← hprod_eq] at hG_gt
        have hm12 : 0 < m₁ * m₂ := mul_pos hm₁ hm₂
        have hB12 : 0 < (B₁'.card : ℝ) * (B₂'.card : ℝ) :=
          mul_pos (Nat.cast_pos.mpr hB₁'_ne.card_pos) (Nat.cast_pos.mpr hB₂'_ne.card_pos)
        have hnum_gt : δ₀ * ((B₁'.card : ℝ) * (B₂'.card : ℝ)) <
            ((A.filter fun p => p.1 ∈ B₁' ∧ p.2 ∈ B₂').card : ℝ) -
              α * ((B₁'.card : ℝ) * (B₂'.card : ℝ)) := by
          rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hm12] at hG_gt
          exact hG_gt
        rw [lt_div_iff₀ hB12]
        linarith
      · rw [hprod_eq]
        exact hsz

/-! ### Section 2: Universal finite-set Bhattacharyya inequality -/

/-- Universal `Q`-bin Bhattacharyya inequality: if `a : Q → ℝ` is nonnegative on a nonempty
finite set `S` with average square `1` and average `L¹` deviation of `a²` from `1` at least
`v ≥ 0`, then the average of `a` over `S` is at most `1 - v² / 8`. -/
theorem avg_le_one_sub_sq_div_eight_of_l1_sq {Q : Type*} {S : Finset Q} (hS : S.Nonempty)
    (a : Q → ℝ) (ha : ∀ q ∈ S, 0 ≤ a q)
    (hsq : (∑ q ∈ S, a q ^ 2) / (S.card : ℝ) = 1) {v : ℝ} (hv : 0 ≤ v)
    (hl1 : v ≤ (∑ q ∈ S, |a q ^ 2 - 1|) / (S.card : ℝ)) :
    (∑ q ∈ S, a q) / (S.card : ℝ) ≤ 1 - v ^ 2 / 8 := by
  have hcard : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hsum_sq : ∑ q ∈ S, a q ^ 2 = (S.card : ℝ) := (div_eq_one_iff_eq hcard.ne').mp hsq
  set B : ℝ := (∑ q ∈ S, a q) / (S.card : ℝ)
  have hB_nonneg : 0 ≤ B := div_nonneg (sum_nonneg ha) hcard.le
  have hsum_a : ∑ q ∈ S, a q = B * (S.card : ℝ) := (div_eq_iff hcard.ne').mp rfl
  have hl1_eq : ∑ q ∈ S, |a q ^ 2 - 1| = ∑ q ∈ S, |a q - 1| * (a q + 1) := by
    refine sum_congr rfl fun q hq => ?_
    have hpos : 0 ≤ a q + 1 := by linarith [ha q hq]
    rw [show a q ^ 2 - 1 = (a q - 1) * (a q + 1) by ring, abs_mul, abs_of_nonneg hpos]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun q => |a q - 1|) (fun q => a q + 1)
  have hsum1 : ∑ q ∈ S, |a q - 1| ^ 2 = 2 * (S.card : ℝ) * (1 - B) := by
    have h1 : ∑ q ∈ S, |a q - 1| ^ 2 = ∑ q ∈ S, (a q ^ 2 - 2 * a q + 1) := by
      refine sum_congr rfl fun q _ => ?_
      rw [sq_abs]
      ring
    rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one,
      hsum_sq, hsum_a]
    ring
  have hsum2 : ∑ q ∈ S, (a q + 1) ^ 2 = 2 * (S.card : ℝ) * (1 + B) := by
    have h2 : ∑ q ∈ S, (a q + 1) ^ 2 = ∑ q ∈ S, (a q ^ 2 + 2 * a q + 1) :=
      sum_congr rfl fun q _ => by ring
    rw [h2, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one,
      hsum_sq, hsum_a]
    ring
  have hv_sq : v ^ 2 ≤ 4 * (1 - B ^ 2) := by
    have hmul : v * (S.card : ℝ) ≤ ∑ q ∈ S, |a q - 1| * (a q + 1) := by
      rw [← hl1_eq]
      exact (le_div_iff₀ hcard).mp hl1
    have hsq_le : (v * (S.card : ℝ)) ^ 2 ≤
        (2 * (S.card : ℝ) * (1 - B)) * (2 * (S.card : ℝ) * (1 + B)) := by
      calc (v * (S.card : ℝ)) ^ 2
          ≤ (∑ q ∈ S, |a q - 1| * (a q + 1)) ^ 2 := by
            exact pow_le_pow_left₀ (mul_nonneg hv hcard.le) hmul 2
        _ ≤ (∑ q ∈ S, |a q - 1| ^ 2) * (∑ q ∈ S, (a q + 1) ^ 2) := hcs
        _ = (2 * (S.card : ℝ) * (1 - B)) * (2 * (S.card : ℝ) * (1 + B)) := by
            rw [hsum1, hsum2]
    have hcard_sq : (0 : ℝ) < (S.card : ℝ) ^ 2 := sq_pos_of_pos hcard
    nlinarith
  have hv_le4 : v ^ 2 ≤ 4 := by nlinarith [sq_nonneg B]
  have hrhs_nonneg : 0 ≤ 1 - v ^ 2 / 8 := by linarith
  have hB_sq : B ^ 2 ≤ (1 - v ^ 2 / 8) ^ 2 := by nlinarith [sq_nonneg (v ^ 2)]
  nlinarith [sq_nonneg (1 - v ^ 2 / 8 - B)]

/-! ### Section 3: Additive characters and bilinear Fourier uniformity on `Fin m → ZMod p` -/

private lemma card_vec_zmod (p m : ℕ) [NeZero p] :
    (Fintype.card (Fin m → ZMod p) : ℝ) = (p : ℝ) ^ m := by
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]

private noncomputable def vecChar (p m : ℕ) [NeZero p] (r x : Fin m → ZMod p) : ℂ :=
  ZMod.stdAddChar (∑ i : Fin m, r i * x i)

private lemma vecChar_eq_prod (p m : ℕ) [NeZero p] (r x : Fin m → ZMod p) :
    vecChar p m r x = ∏ i : Fin m, ZMod.stdAddChar (r i * x i) := by
  dsimp only [vecChar]
  suffices ∀ s : Finset (Fin m),
      ZMod.stdAddChar (∑ i ∈ s, r i * x i) = ∏ i ∈ s, ZMod.stdAddChar (r i * x i) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty, prod_empty, AddChar.map_zero_eq_one]
  | insert a s ha ih =>
      rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

private lemma vecChar_comm (p m : ℕ) [NeZero p] (r x : Fin m → ZMod p) :
    vecChar p m r x = vecChar p m x r := by
  dsimp only [vecChar]
  congr 1
  exact sum_congr rfl fun i _ => mul_comm _ _

private lemma vecChar_zero_left (p m : ℕ) [NeZero p] (x : Fin m → ZMod p) :
    vecChar p m 0 x = 1 := by
  simp only [vecChar, Pi.zero_apply, zero_mul, sum_const_zero, AddChar.map_zero_eq_one]

private lemma vecChar_add_right (p m : ℕ) [NeZero p] (r x y : Fin m → ZMod p) :
    vecChar p m r (x + y) = vecChar p m r x * vecChar p m r y := by
  dsimp only [vecChar]
  have hsum : ∑ i : Fin m, r i * (x + y) i =
      (∑ i : Fin m, r i * x i) + (∑ i : Fin m, r i * y i) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => mul_add _ _ _
  rw [hsum, AddChar.map_add_eq_mul]

private lemma vecChar_neg_right (p m : ℕ) [NeZero p] (r x : Fin m → ZMod p) :
    vecChar p m r (-x) = star (vecChar p m r x) := by
  dsimp only [vecChar]
  have hsum : ∑ i : Fin m, r i * (-x) i = -(∑ i : Fin m, r i * x i) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => mul_neg _ _
  rw [hsum, AddChar.map_neg_eq_conj, Complex.star_def]

private lemma vecChar_neg_left (p m : ℕ) [NeZero p] (r x : Fin m → ZMod p) :
    vecChar p m (-r) x = star (vecChar p m r x) := by
  rw [vecChar_comm, vecChar_neg_right, vecChar_comm]

private lemma sum_vecChar_right (p m : ℕ) [NeZero p] (r : Fin m → ZMod p) :
    ∑ x : Fin m → ZMod p, vecChar p m r x = if r = 0 then (p : ℂ) ^ m else 0 := by
  simp_rw [vecChar_eq_prod]
  rw [← Fintype.prod_sum (fun i a => ZMod.stdAddChar (r i * a))]
  have h1 : ∀ i : Fin m, ∑ a : ZMod p, ZMod.stdAddChar (r i * a) =
      if r i = 0 then (p : ℂ) else 0 := fun i => by
    simp_rw [mul_comm (r i)]
    rw [AddChar.sum_mulShift (r i) (ZMod.isPrimitive_stdAddChar p), ZMod.card]
    split_ifs <;> simp only [Nat.cast_zero]
  simp_rw [h1]
  by_cases hr : r = 0
  · subst hr
    simp only [Pi.zero_apply, ite_true, prod_const, card_univ, Fintype.card_fin]
  · rw [ite_eq_right hr]
    have hex : ∃ i : Fin m, r i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hr (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    exact prod_eq_zero (mem_univ i₀) (ite_eq_right hi₀)

private lemma sum_vecChar_left (p m : ℕ) [NeZero p] (x : Fin m → ZMod p) :
    ∑ r : Fin m → ZMod p, vecChar p m r x = if x = 0 then (p : ℂ) ^ m else 0 := by
  simp_rw [vecChar_comm]
  exact sum_vecChar_right p m x

private noncomputable def fourierHat (p m : ℕ) [NeZero p] (φ : (Fin m → ZMod p) → ℂ)
    (r : Fin m → ZMod p) : ℂ :=
  ((p : ℂ) ^ m)⁻¹ * ∑ x : Fin m → ZMod p, φ x * star (vecChar p m r x)

private lemma fourier_inversion (p m : ℕ) [NeZero p] (φ : (Fin m → ZMod p) → ℂ)
    (z : Fin m → ZMod p) :
    ∑ r : Fin m → ZMod p, fourierHat p m φ r * vecChar p m r z = φ z := by
  have hp_ne : (p : ℂ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (NeZero.ne p))
  dsimp only [fourierHat]
  calc ∑ r : Fin m → ZMod p, (((p : ℂ) ^ m)⁻¹ * ∑ x, φ x * star (vecChar p m r x)) *
          vecChar p m r z
      = ((p : ℂ) ^ m)⁻¹ * ∑ x, φ x * ∑ r, vecChar p m r (z - x) := by
        calc ∑ r, (((p : ℂ) ^ m)⁻¹ * ∑ x, φ x * star (vecChar p m r x)) * vecChar p m r z
            = ∑ r, ((p : ℂ) ^ m)⁻¹ * ∑ x, φ x * (star (vecChar p m r x) * vecChar p m r z) :=
              sum_congr rfl fun r _ => by
                rw [mul_assoc, sum_mul]
                congr 1
                exact sum_congr rfl fun x _ => by ring
          _ = ((p : ℂ) ^ m)⁻¹ * ∑ r, ∑ x, φ x * vecChar p m r (z - x) := by
              rw [← mul_sum]
              congr 1
              refine sum_congr rfl fun r _ => sum_congr rfl fun x _ => ?_
              rw [sub_eq_add_neg, vecChar_add_right, vecChar_neg_right, mul_comm (vecChar p m r z)]
          _ = ((p : ℂ) ^ m)⁻¹ * ∑ x, φ x * ∑ r, vecChar p m r (z - x) := by
              rw [sum_comm]
              congr 1
              exact sum_congr rfl fun x _ => (mul_sum _ _ _).symm
    _ = ((p : ℂ) ^ m)⁻¹ * (φ z * (p : ℂ) ^ m) := by
        congr 1
        simp_rw [sum_vecChar_left]
        rw [sum_eq_single z]
        · rw [sub_self, ite_eq_left rfl]
        · intro x _ hxz
          rw [ite_eq_right (sub_ne_zero.mpr hxz.symm), mul_zero]
        · intro hz; exact absurd (mem_univ z) hz
    _ = φ z := by field_simp [hp_ne]

private lemma fourier_parseval (p m : ℕ) [NeZero p] (φ : (Fin m → ZMod p) → ℂ) :
    ∑ r : Fin m → ZMod p, ‖fourierHat p m φ r‖ ^ 2 =
      ((p : ℝ) ^ m)⁻¹ * ∑ x : Fin m → ZMod p, ‖φ x‖ ^ 2 := by
  have hp_ne : (p : ℂ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (NeZero.ne p))
  have hnorm_sq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hC : ((∑ r : Fin m → ZMod p, ‖fourierHat p m φ r‖ ^ 2 : ℝ) : ℂ) =
      (((p : ℝ) ^ m)⁻¹ * ∑ x : Fin m → ZMod p, ‖φ x‖ ^ 2 : ℝ) := by
    push_cast
    simp_rw [hnorm_sq]
    dsimp only [fourierHat]
    have hstar_inv : star (((p : ℂ) ^ m)⁻¹) = ((p : ℂ) ^ m)⁻¹ := by
      simp only [star_inv₀, star_pow, Complex.star_def, Complex.conj_natCast]
    calc ∑ r, (((p : ℂ) ^ m)⁻¹ * ∑ x, φ x * star (vecChar p m r x)) *
            star (((p : ℂ) ^ m)⁻¹ * ∑ y, φ y * star (vecChar p m r y))
        = (((p : ℂ) ^ m)⁻¹) ^ 2 * ∑ x, ∑ y, φ x * star (φ y) *
            ∑ r, vecChar p m r (y - x) := by
          have h1 : ∀ r, (((p : ℂ) ^ m)⁻¹ * ∑ x, φ x * star (vecChar p m r x)) *
              star (((p : ℂ) ^ m)⁻¹ * ∑ y, φ y * star (vecChar p m r y)) =
              (((p : ℂ) ^ m)⁻¹) ^ 2 * ∑ x, ∑ y, φ x * star (φ y) * vecChar p m r (y - x) := by
            intro r
            rw [star_mul', hstar_inv, star_sum]
            have hstar_term : ∀ y, star (φ y * star (vecChar p m r y)) =
                star (φ y) * vecChar p m r y := fun y => by
              rw [star_mul', star_star, mul_comm]
            simp_rw [hstar_term]
            have hprod : (∑ x, φ x * star (vecChar p m r x)) * (∑ y, star (φ y) * vecChar p m r y) =
                ∑ x, ∑ y, φ x * star (φ y) * vecChar p m r (y - x) := by
              rw [sum_mul]
              refine sum_congr rfl fun x _ => ?_
              rw [mul_sum]
              refine sum_congr rfl fun y _ => ?_
              rw [sub_eq_add_neg, vecChar_add_right, vecChar_neg_right]
              ring
            rw [← hprod]
            ring
          simp_rw [h1, ← mul_sum]
          congr 1
          rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun y _ => (mul_sum _ _ _).symm
      _ = (((p : ℂ) ^ m)⁻¹) ^ 2 * ∑ x, φ x * star (φ x) * (p : ℂ) ^ m := by
          congr 1
          refine sum_congr rfl fun x _ => ?_
          simp_rw [sum_vecChar_left]
          rw [sum_eq_single x]
          · rw [sub_self, ite_eq_left rfl]
          · intro y _ hyx
            rw [ite_eq_right (sub_ne_zero.mpr hyx), mul_zero]
          · intro hx; exact absurd (mem_univ x) hx
      _ = ((p : ℂ) ^ m)⁻¹ * ∑ x, φ x * star (φ x) := by
          rw [← sum_mul]
          field_simp [hp_ne]
  exact Complex.ofReal_injective hC

private def IsFourierUniform (p m : ℕ) [NeZero p] (B : Finset (Fin m → ZMod p)) (η : ℝ) : Prop :=
  ∀ r : Fin m → ZMod p, r ≠ 0 →
    ‖fourierHat p m (fun x => if x ∈ B then (1 : ℂ) else 0) r‖ ≤ η

private lemma fourierHat_balanced_norm_le (p m : ℕ) [NeZero p]
    {B : Finset (Fin m → ZMod p)} {η : ℝ} (hη : 0 ≤ η) (hu : IsFourierUniform p m B η)
    (r : Fin m → ZMod p) :
    let β : ℝ := (B.card : ℝ) / (p : ℝ) ^ m
    ‖fourierHat p m (fun x => (((if x ∈ B then (1 : ℝ) else 0) - β : ℝ) : ℂ)) r‖ ≤ η := by
  intro β
  have hp_ne : (p : ℂ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (NeZero.ne p))
  by_cases hr : r = 0
  · subst hr
    have hzero :
        fourierHat p m (fun x => (((if x ∈ B then (1 : ℝ) else 0) - β : ℝ) : ℂ)) 0 = 0 := by
      dsimp only [fourierHat]
      simp_rw [vecChar_zero_left, star_one, mul_one, Complex.ofReal_sub, sum_sub_distrib,
        sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
      have h1 :
          (∑ x : Fin m → ZMod p, ((if x ∈ B then (1 : ℝ) else 0 : ℝ) : ℂ)) = (B.card : ℂ) := by
        have hpt : ∀ x : Fin m → ZMod p, ((if x ∈ B then (1 : ℝ) else 0 : ℝ) : ℂ) =
            if x ∈ B then (1 : ℂ) else 0 := fun x => by
          split_ifs <;> simp only [Complex.ofReal_one, Complex.ofReal_zero]
        simp_rw [hpt, sum_boole, filter_mem_eq_inter, univ_inter]
      rw [h1]
      dsimp only [β]
      push_cast
      field_simp [hp_ne]
      ring
    rw [hzero, norm_zero]
    exact hη
  · have heq : fourierHat p m (fun x => (((if x ∈ B then (1 : ℝ) else 0) - β : ℝ) : ℂ)) r =
        fourierHat p m (fun x => if x ∈ B then (1 : ℂ) else 0) r := by
      dsimp only [fourierHat]
      congr 1
      have hsplit : ∑ x : Fin m → ZMod p,
            (((if x ∈ B then (1 : ℝ) else 0) - β : ℝ) : ℂ) * star (vecChar p m r x) =
          (∑ x : Fin m → ZMod p, (if x ∈ B then (1 : ℂ) else 0) * star (vecChar p m r x)) -
          (β : ℂ) * ∑ x : Fin m → ZMod p, vecChar p m (-r) x := by
        simp_rw [Complex.ofReal_sub, sub_mul, sum_sub_distrib, ← mul_sum, ← vecChar_neg_left]
        congr 1
        refine sum_congr rfl fun x _ => ?_
        split_ifs <;> simp only [Complex.ofReal_one, Complex.ofReal_zero]
      rw [hsplit, sum_vecChar_right, ite_eq_right (neg_ne_zero.mpr hr), mul_zero, sub_zero]
    rw [heq]
    exact hu r hr

/-- Bilinear Fourier-uniformity estimate on `Fin m → ZMod p`. -/
private lemma abs_sum_bilinear_sub_le (p m : ℕ) [NeZero p]
    {B : Finset (Fin m → ZMod p)} {η : ℝ} (hη : 0 ≤ η) (hu : IsFourierUniform p m B η)
    (φ ψ : (Fin m → ZMod p) → ℝ) :
    let β : ℝ := (B.card : ℝ) / (p : ℝ) ^ m
    let b : (Fin m → ZMod p) → ℝ := fun z => (if z ∈ B then (1 : ℝ) else 0) - β
    |∑ x, ∑ y, φ x * ψ y * b (x - y)| ≤
      η * (p : ℝ) ^ m * Real.sqrt (∑ x, φ x ^ 2) * Real.sqrt (∑ y, ψ y ^ 2) := by
  intro β b
  set N : ℝ := (p : ℝ) ^ m
  have hN_pos : 0 < N := pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))) m
  have hN_c : (N : ℂ) = (p : ℂ) ^ m := by dsimp only [N]; push_cast; rfl
  have hN_ne : (p : ℂ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (NeZero.ne p))
  have hC : ((∑ x, ∑ y, φ x * ψ y * b (x - y) : ℝ) : ℂ) =
      ((p : ℂ) ^ m) ^ 2 * ∑ r : Fin m → ZMod p,
        fourierHat p m (fun z => (b z : ℂ)) r *
        fourierHat p m (fun x => (φ x : ℂ)) (-r) *
        fourierHat p m (fun y => (ψ y : ℂ)) r := by
    push_cast
    have hinv : ∀ x y : Fin m → ZMod p,
        (b (x - y) : ℂ) = ∑ r, fourierHat p m (fun z => (b z : ℂ)) r *
          vecChar p m r x * star (vecChar p m r y) := fun x y => by
      rw [← fourier_inversion p m (fun z => (b z : ℂ)) (x - y)]
      refine sum_congr rfl fun r _ => ?_
      rw [sub_eq_add_neg, vecChar_add_right, vecChar_neg_right, mul_assoc]
    simp_rw [hinv]
    calc ∑ x, ∑ y, (φ x : ℂ) * (ψ y : ℂ) *
            ∑ r, fourierHat p m (fun z => (b z : ℂ)) r *
              vecChar p m r x * star (vecChar p m r y)
        = ∑ r, fourierHat p m (fun z => (b z : ℂ)) r *
            (∑ x, (φ x : ℂ) * star (vecChar p m (-r) x)) *
            (∑ y, (ψ y : ℂ) * star (vecChar p m r y)) := by
          have h1 : ∀ x y, (φ x : ℂ) * (ψ y : ℂ) *
              ∑ r, fourierHat p m (fun z => (b z : ℂ)) r *
                vecChar p m r x * star (vecChar p m r y) =
              ∑ r, fourierHat p m (fun z => (b z : ℂ)) r *
                ((φ x : ℂ) * star (vecChar p m (-r) x)) *
                ((ψ y : ℂ) * star (vecChar p m r y)) := fun x y => by
            rw [mul_sum]
            refine sum_congr rfl fun r _ => ?_
            rw [vecChar_neg_left, star_star]
            ring
          simp_rw [h1]
          rw [sum_comm]
          calc ∑ y, ∑ x, ∑ r, fourierHat p m (fun z => (b z : ℂ)) r *
                  ((φ x : ℂ) * star (vecChar p m (-r) x)) *
                  ((ψ y : ℂ) * star (vecChar p m r y))
              = ∑ r, ∑ y, ∑ x, fourierHat p m (fun z => (b z : ℂ)) r *
                  ((φ x : ℂ) * star (vecChar p m (-r) x)) *
                  ((ψ y : ℂ) * star (vecChar p m r y)) := by
                calc ∑ y, ∑ x, ∑ r, _ = ∑ y, ∑ r, ∑ x, _ := sum_congr rfl fun _ _ => sum_comm
                  _ = ∑ r, ∑ y, ∑ x, _ := sum_comm
            _ = _ := sum_congr rfl fun r _ => by
                simp_rw [← sum_mul, ← mul_sum]
      _ = ((p : ℂ) ^ m) ^ 2 * ∑ r, fourierHat p m (fun z => (b z : ℂ)) r *
            fourierHat p m (fun x => (φ x : ℂ)) (-r) *
            fourierHat p m (fun y => (ψ y : ℂ)) r := by
          rw [mul_sum]
          refine sum_congr rfl fun r _ => ?_
          dsimp only [fourierHat]
          field_simp [hN_ne]
  have hnorm_le : |∑ x, ∑ y, φ x * ψ y * b (x - y)| ≤
      η * N ^ 2 * ∑ r : Fin m → ZMod p,
        ‖fourierHat p m (fun x => (φ x : ℂ)) (-r)‖ *
        ‖fourierHat p m (fun y => (ψ y : ℂ)) r‖ := by
    have hlhs : |∑ x, ∑ y, φ x * ψ y * b (x - y)| =
        ‖((∑ x, ∑ y, φ x * ψ y * b (x - y) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hlhs, hC, norm_mul, norm_pow, ← hN_c, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hN_pos]
    calc N ^ 2 * ‖∑ r, fourierHat p m (fun z => (b z : ℂ)) r *
            fourierHat p m (fun x => (φ x : ℂ)) (-r) *
            fourierHat p m (fun y => (ψ y : ℂ)) r‖
        ≤ N ^ 2 * ∑ r, ‖fourierHat p m (fun z => (b z : ℂ)) r *
            fourierHat p m (fun x => (φ x : ℂ)) (-r) *
            fourierHat p m (fun y => (ψ y : ℂ)) r‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sq_nonneg N)
      _ ≤ N ^ 2 * ∑ r, η * (‖fourierHat p m (fun x => (φ x : ℂ)) (-r)‖ *
            ‖fourierHat p m (fun y => (ψ y : ℂ)) r‖) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => ?_) (sq_nonneg N)
          rw [norm_mul, norm_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_right (fourierHat_balanced_norm_le p m hη hu r) (by positivity)
      _ = η * N ^ 2 * ∑ r, ‖fourierHat p m (fun x => (φ x : ℂ)) (-r)‖ *
            ‖fourierHat p m (fun y => (ψ y : ℂ)) r‖ := by
          rw [← mul_sum]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin m → ZMod p))
    (fun r => ‖fourierHat p m (fun x => (φ x : ℂ)) (-r)‖)
    (fun r => ‖fourierHat p m (fun y => (ψ y : ℂ)) r‖)
  have hneg_sum : ∑ r : Fin m → ZMod p, ‖fourierHat p m (fun x => (φ x : ℂ)) (-r)‖ ^ 2 =
      ∑ r : Fin m → ZMod p, ‖fourierHat p m (fun x => (φ x : ℂ)) r‖ ^ 2 :=
    Fintype.sum_equiv (Equiv.neg _) _ _ fun _ => rfl
  rw [hneg_sum, fourier_parseval, fourier_parseval] at hcs
  have hnorm_real_sq : ∀ f : (Fin m → ZMod p) → ℝ,
      ∑ x, ‖(f x : ℂ)‖ ^ 2 = ∑ x, f x ^ 2 := fun f =>
    sum_congr rfl fun x _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hnorm_real_sq φ, hnorm_real_sq ψ] at hcs
  have hsqrt_le : ∑ r : Fin m → ZMod p,
      ‖fourierHat p m (fun x => (φ x : ℂ)) (-r)‖ *
      ‖fourierHat p m (fun y => (ψ y : ℂ)) r‖ ≤
      N⁻¹ * Real.sqrt (∑ x, φ x ^ 2) * Real.sqrt (∑ y, ψ y ^ 2) := by
    have h1 := Real.sqrt_le_sqrt hcs
    have hφ_nn : 0 ≤ N⁻¹ * ∑ x, φ x ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hN_pos.le) (sum_nonneg fun _ _ => sq_nonneg _)
    rw [Real.sqrt_sq (sum_nonneg fun _ _ => by positivity),
      Real.sqrt_mul hφ_nn, Real.sqrt_mul (inv_nonneg.mpr hN_pos.le),
      Real.sqrt_mul (inv_nonneg.mpr hN_pos.le)] at h1
    have hinv_sq : Real.sqrt N⁻¹ * Real.sqrt N⁻¹ = N⁻¹ := Real.mul_self_sqrt (by positivity)
    calc ∑ r, ‖fourierHat p m (fun x => (φ x : ℂ)) (-r)‖ *
            ‖fourierHat p m (fun y => (ψ y : ℂ)) r‖
        ≤ Real.sqrt N⁻¹ * Real.sqrt (∑ x, φ x ^ 2) * (Real.sqrt N⁻¹ * Real.sqrt (∑ y, ψ y ^ 2)) :=
          h1
      _ = (Real.sqrt N⁻¹ * Real.sqrt N⁻¹) * Real.sqrt (∑ x, φ x ^ 2) * Real.sqrt (∑ y, ψ y ^ 2) :=
          by ring
      _ = N⁻¹ * Real.sqrt (∑ x, φ x ^ 2) * Real.sqrt (∑ y, ψ y ^ 2) := by rw [hinv_sq]
  calc |∑ x, ∑ y, φ x * ψ y * b (x - y)|
      ≤ η * N ^ 2 * (N⁻¹ * Real.sqrt (∑ x, φ x ^ 2) * Real.sqrt (∑ y, ψ y ^ 2)) :=
        hnorm_le.trans (mul_le_mul_of_nonneg_left hsqrt_le (by positivity))
    _ = η * N * Real.sqrt (∑ x, φ x ^ 2) * Real.sqrt (∑ y, ψ y ^ 2) := by
        field_simp [hN_pos.ne']

/-! ### Section 4: Box-norm-free `+2⁻¹¹ α²` sub-rectangle increment -/

private lemma corner_shift_eq_zero {G : Type*} [AddCommGroup G]
    {A : Finset (G × G)} (hcf : IsCornerFree (A : Set (G × G)))
    {x y d : G} (h1 : (x, y) ∈ A) (h2 : (x + d, y) ∈ A) (h3 : (x, y + d) ∈ A) : d = 0 := by
  have hx : x = x + d := hcf ⟨h1, h3, h2, by abel⟩
  have h0 : x + d = x + 0 := by rw [add_zero]; exact hx.symm
  exact add_left_cancel h0

private lemma sq_inc_branch4_parseval (p m : ℕ) [NeZero p]
    {B₁ B₂ B₂hat : Finset (Fin m → ZMod p)} (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty)
    (hhat_sub : B₂hat ⊆ B₂) (hhat_ne : B₂hat.Nonempty)
    (hhat_gt_half : (1 / 2 : ℝ) * (B₂.card : ℝ) < (B₂hat.card : ℝ))
    {A : Finset ((Fin m → ZMod p) × (Fin m → ZMod p))} (hsub : A ⊆ B₁ ×ˢ B₂) (hA : A.Nonempty)
    (hcf : IsCornerFree (A : Set ((Fin m → ZMod p) × (Fin m → ZMod p))))
    {η : ℝ} (hη_nn : 0 ≤ η) (hu₂ : IsFourierUniform p m B₂ η)
    (hH1 :
      let N : ℝ := (p : ℝ) ^ m
      let β₁ : ℝ := (B₁.card : ℝ) / N
      let β₂ : ℝ := (B₂.card : ℝ) / N
      let α : ℝ := (A.card : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ))
      8 ≤ α ^ 2 * β₁ * β₂ * N)
    (hH2 :
      let N : ℝ := (p : ℝ) ^ m
      let β₁ : ℝ := (B₁.card : ℝ) / N
      let β₂ : ℝ := (B₂.card : ℝ) / N
      let α : ℝ := (A.card : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ))
      η ≤ (2 : ℝ) ^ (-24 : ℤ) * α ^ 6 * (β₁ * β₂) * Real.sqrt (β₁ * β₂))
    (hαhat_gt_1516 :
      let α : ℝ := (A.card : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ))
      let Ahat := A.filter fun q => q.1 ∈ B₁ ∧ q.2 ∈ B₂hat
      let αhat : ℝ := (Ahat.card : ℝ) / ((B₁.card : ℝ) * (B₂hat.card : ℝ))
      (15 / 16 : ℝ) * α < αhat) :
    let N : ℝ := (p : ℝ) ^ m
    let β₁ : ℝ := (B₁.card : ℝ) / N
    let β₂ : ℝ := (B₂.card : ℝ) / N
    let α : ℝ := (A.card : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ))
    let Ahat := A.filter fun q => q.1 ∈ B₁ ∧ q.2 ∈ B₂hat
    let αhat : ℝ := (Ahat.card : ℝ) / ((B₁.card : ℝ) * (B₂hat.card : ℝ))
    let ghat : (Fin m → ZMod p) → (Fin m → ZMod p) → ℝ := fun x y =>
      (if (x, y) ∈ Ahat then (1 : ℝ) else 0) -
        αhat * (if x ∈ B₁ then (1 : ℝ) else 0) * (if y ∈ B₂hat then (1 : ℝ) else 0)
    let Jhat : (Fin m → ZMod p) → (Fin m → ZMod p) → ℝ := fun y y' =>
      ∑ t : Fin m → ZMod p, (if (t - y, y) ∈ Ahat then (1 : ℝ) else 0) *
        (if (t - y', y') ∈ Ahat then (1 : ℝ) else 0)
    let Ehat : ℝ := ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, Jhat y y'
    (225 / 1024 : ℝ) * α ^ 2 * β₁ ^ 2 * β₂ ^ 2 * N ^ 3 < Ehat ∧
    αhat * Ehat ^ 2 / (8 * β₁ * β₂ ^ 2 * N ^ 2) ≤
      ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, Jhat y y' * (∑ x ∈ B₁, ghat x y * ghat x y') := by
  classical
  dsimp only at hH1 hH2 hαhat_gt_1516 ⊢
  let G := Fin m → ZMod p
  set N : ℝ := (p : ℝ) ^ m with hN_def
  set m₁ : ℝ := (B₁.card : ℝ) with hm₁_def
  set m₂ : ℝ := (B₂.card : ℝ) with hm₂_def
  set β₁ : ℝ := m₁ / N
  set β₂ : ℝ := m₂ / N with hβ₂_def
  set α : ℝ := (A.card : ℝ) / (m₁ * m₂)
  have hN_pos : 0 < N := pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))) m
  have hm₁ : 0 < m₁ := Nat.cast_pos.mpr hB₁.card_pos
  have hm₂ : 0 < m₂ := Nat.cast_pos.mpr hB₂.card_pos
  have hβ₁_pos : 0 < β₁ := div_pos hm₁ hN_pos
  have hβ₂_pos : 0 < β₂ := div_pos hm₂ hN_pos
  have hβ₁_le : β₁ ≤ 1 := by
    refine (div_le_one hN_pos).mpr ?_
    dsimp only [m₁, N]; rw [← card_vec_zmod p m]; exact Nat.cast_le.mpr (card_le_univ B₁)
  have hβ₂_le : β₂ ≤ 1 := by
    refine (div_le_one hN_pos).mpr ?_
    dsimp only [m₂, N]; rw [← card_vec_zmod p m]; exact Nat.cast_le.mpr (card_le_univ B₂)
  have hα_pos : 0 < α := div_pos (Nat.cast_pos.mpr hA.card_pos) (mul_pos hm₁ hm₂)
  have hα_le : α ≤ 1 := by
    refine (div_le_one (mul_pos hm₁ hm₂)).mpr ?_
    have hle := card_le_card hsub; rw [card_product] at hle
    dsimp only [m₁, m₂]; exact_mod_cast hle
  have hhat_pos : (0 : ℝ) < (B₂hat.card : ℝ) := Nat.cast_pos.mpr hhat_ne.card_pos
  have hhat_le : (B₂hat.card : ℝ) ≤ m₂ := Nat.cast_le.mpr (card_le_card hhat_sub)
  set β₂hat : ℝ := (B₂hat.card : ℝ) / N
  have hβ₂hat_gt : (1 / 2 : ℝ) * β₂ < β₂hat := by
    dsimp only [β₂, β₂hat]; rw [← mul_div_assoc]
    exact (div_lt_div_iff_of_pos_right hN_pos).mpr hhat_gt_half
  have hβ₂hat_le : β₂hat ≤ β₂ := div_le_div_of_nonneg_right hhat_le hN_pos.le
  have hβ₂hat_pos : 0 < β₂hat := by linarith only [hβ₂_pos, hβ₂hat_gt]
  set Ahat : Finset (G × G) := A.filter fun q => q.1 ∈ B₁ ∧ q.2 ∈ B₂hat
  have hAhat_sub : Ahat ⊆ B₁ ×ˢ B₂hat := fun q hq => mem_product.mpr (mem_filter.mp hq).2
  set αhat : ℝ := (Ahat.card : ℝ) / (m₁ * (B₂hat.card : ℝ))
  have hαhat_pos : 0 < αhat := lt_trans (mul_pos (by norm_num) hα_pos) hαhat_gt_1516
  have hαhat_le1 : αhat ≤ 1 := by
    refine (div_le_one (mul_pos hm₁ hhat_pos)).mpr ?_
    have hle := card_le_card hAhat_sub; rw [card_product] at hle
    dsimp only [m₁]; exact_mod_cast hle
  -- Sub-step 1: Exact anti-diagonal deficit
  let ghat : G → G → ℝ := fun x y =>
    (if (x, y) ∈ Ahat then (1 : ℝ) else 0) -
      αhat * (if x ∈ B₁ then (1 : ℝ) else 0) * (if y ∈ B₂hat then (1 : ℝ) else 0)
  have hghat_abs : ∀ x y, |ghat x y| ≤ 1 := fun x y => by
    dsimp only [ghat]
    by_cases h1 : (x, y) ∈ Ahat
    · obtain ⟨hx, hy⟩ := mem_product.mp (hAhat_sub h1)
      rw [ite_eq_left h1, ite_eq_left hx, ite_eq_left hy, mul_one, mul_one, abs_le]
      constructor <;> linarith
    · rw [ite_eq_right h1]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  let Rhat : G → Finset G := fun t => B₁.filter fun x => (x, t - x) ∈ Ahat
  let Chat : G → Finset G := fun t => B₂hat.filter fun y => (t - y, y) ∈ Ahat
  have hR_card_eq_C : ∀ t, (Rhat t).card = (Chat t).card := fun t => by
    refine Finset.card_bij (fun x _ => t - x) ?_ ?_ ?_
    · intro x hx
      have hmem := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨(mem_product.mp (hAhat_sub hmem)).2, by
        simpa only [sub_sub_cancel] using hmem⟩
    · intro x₁ _ x₂ _ h
      have := congrArg (fun z => t - z) h
      simpa only [sub_sub_cancel] using this
    · intro y hy
      have hmem := (mem_filter.mp hy).2
      exact ⟨t - y, mem_filter.mpr ⟨(mem_product.mp (hAhat_sub hmem)).1, by
        simpa only [sub_sub_cancel] using hmem⟩, sub_sub_cancel t y⟩
  let ahat : G → ℝ := fun t => ((Rhat t).card : ℝ)
  have hsum_ahat : ∑ t : G, ahat t = (Ahat.card : ℝ) := by
    dsimp only [ahat]
    norm_cast
    rw [← card_sigma]
    refine Finset.card_bij (fun p _ => (p.2, p.1 - p.2)) ?_ ?_ ?_
    · intro ⟨t, x⟩ htx
      exact (mem_filter.mp (mem_sigma.mp htx).2).2
    · intro ⟨t₁, x₁⟩ _ ⟨t₂, x₂⟩ _ heq
      obtain ⟨hx, hy⟩ := Prod.mk.inj heq
      subst hx
      have ht : t₁ = t₂ := by
        have := congrArg (fun z => z + x₁) hy
        simpa only [sub_add_cancel] using this
      subst ht; rfl
    · intro ⟨x, y⟩ hxy
      refine ⟨⟨x + y, x⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr
        ⟨(mem_product.mp (hAhat_sub hxy)).1,
          by simpa only [add_sub_cancel_left] using hxy⟩⟩,
        by simp only [add_sub_cancel_left]⟩
  set Ehat : ℝ := ∑ t : G, ahat t ^ 2
  have hm1_eq : m₁ = β₁ * N := by dsimp only [β₁]; exact (div_mul_cancel₀ m₁ hN_pos.ne').symm
  have hhat_eq : (B₂hat.card : ℝ) = β₂hat * N := by
    dsimp only [β₂hat]; exact (div_mul_cancel₀ _ hN_pos.ne').symm
  have hcard_G : (Fintype.card G : ℝ) = N := card_vec_zmod p m
  have hAhat_eq_prod : (Ahat.card : ℝ) = αhat * β₁ * β₂hat * N ^ 2 := by
    have h1 : (Ahat.card : ℝ) = αhat * (m₁ * (B₂hat.card : ℝ)) := by
      dsimp only [αhat]; exact (div_mul_cancel₀ _ (mul_ne_zero hm₁.ne' hhat_pos.ne')).symm
    rw [h1, hm1_eq, hhat_eq]
    ring
  clear_value N m₁ m₂ β₁ β₂ α β₂hat αhat
  have hEhat_ge : αhat ^ 2 * β₁ ^ 2 * β₂hat ^ 2 * N ^ 3 ≤ Ehat := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset G) (fun _ => (1 : ℝ)) ahat
    simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, hcard_G] at hcs
    rw [hsum_ahat, hAhat_eq_prod] at hcs
    have hN_le : (αhat * β₁ * β₂hat * N ^ 2) ^ 2 / N ≤ Ehat := by
      rw [div_le_iff₀ hN_pos, mul_comm Ehat N]
      change (αhat * β₁ * β₂hat * N ^ 2) ^ 2 ≤ N * Ehat at hcs
      exact hcs
    have heq : (αhat * β₁ * β₂hat * N ^ 2) ^ 2 / N =
        αhat ^ 2 * β₁ ^ 2 * β₂hat ^ 2 * N ^ 3 := by
      field_simp [hN_pos.ne']
    linarith only [hN_le, heq]
  have hEhat_gt_225 : (225 / 1024 : ℝ) * α ^ 2 * β₁ ^ 2 * β₂ ^ 2 * N ^ 3 < Ehat := by
    have h1 : (225 / 256 : ℝ) * α ^ 2 < αhat ^ 2 := by
      have hp := pow_lt_pow_left₀ hαhat_gt_1516 (by positivity) (by decide : 2 ≠ 0)
      have heq : ((15 / 16 : ℝ) * α) ^ 2 = (225 / 256 : ℝ) * α ^ 2 := by ring
      rwa [heq] at hp
    have h2 : (1 / 4 : ℝ) * β₂ ^ 2 < β₂hat ^ 2 := by
      have hp := pow_lt_pow_left₀ hβ₂hat_gt (by positivity) (by decide : 2 ≠ 0)
      have heq : ((1 / 2 : ℝ) * β₂) ^ 2 = (1 / 4 : ℝ) * β₂ ^ 2 := by ring
      rwa [heq] at hp
    have h3 : (225 / 1024 : ℝ) * α ^ 2 * β₂ ^ 2 < αhat ^ 2 * β₂hat ^ 2 := by
      have hmul := mul_lt_mul'' h1 h2 (by positivity) (by positivity)
      have heq : (225 / 256 : ℝ) * α ^ 2 * ((1 / 4 : ℝ) * β₂ ^ 2) =
          (225 / 1024 : ℝ) * α ^ 2 * β₂ ^ 2 := by ring
      rwa [heq] at hmul
    have h4 : 0 < β₁ ^ 2 * N ^ 3 := by positivity
    have h5 := mul_lt_mul_of_pos_right h3 h4
    have heq1 : (225 / 1024 : ℝ) * α ^ 2 * β₂ ^ 2 * (β₁ ^ 2 * N ^ 3) =
        (225 / 1024 : ℝ) * α ^ 2 * β₁ ^ 2 * β₂ ^ 2 * N ^ 3 := by ring
    have heq2 : αhat ^ 2 * β₂hat ^ 2 * (β₁ ^ 2 * N ^ 3) =
        αhat ^ 2 * β₁ ^ 2 * β₂hat ^ 2 * N ^ 3 := by ring
    rw [heq1, heq2] at h5
    exact h5.trans_le hEhat_ge
  have hEhat_pos : 0 < Ehat :=
    lt_trans (by positivity : (0 : ℝ) < (225 / 1024 : ℝ) * α ^ 2 * β₁ ^ 2 * β₂ ^ 2 * N ^ 3)
      hEhat_gt_225
  have hAhat_pos : 0 < (Ahat.card : ℝ) := by rw [hAhat_eq_prod]; positivity
  have hS0_eq : ∑ t : G, ∑ x ∈ Rhat t, ∑ y ∈ Chat t, (-ghat x y) =
      αhat * Ehat - (Ahat.card : ℝ) := by
    have hinner : ∀ t : G, ∑ x ∈ Rhat t, ∑ y ∈ Chat t, (-ghat x y) =
        αhat * ahat t ^ 2 - ahat t := by
      intro t
      have hpt : ∀ x ∈ Rhat t, ∀ y ∈ Chat t,
          -ghat x y = αhat - (if y = t - x then (1 : ℝ) else 0) := by
        intro x hx y hy
        have hxB : x ∈ B₁ := (mem_filter.mp hx).1
        have hyB : y ∈ B₂hat := (mem_filter.mp hy).1
        dsimp only [ghat]
        rw [ite_eq_left hxB, ite_eq_left hyB, mul_one, mul_one]
        have hiff : (x, y) ∈ Ahat ↔ y = t - x := by
          constructor
          · intro hxy
            have h1 : (x, y) ∈ A := (mem_filter.mp hxy).1
            have h2 : (t - y, y) ∈ A := (mem_filter.mp (mem_filter.mp hy).2).1
            have h3 : (x, t - x) ∈ A := (mem_filter.mp (mem_filter.mp hx).2).1
            have hd : t - x - y = 0 := corner_shift_eq_zero hcf h1
              (by rw [show x + (t - x - y) = t - y by abel]; exact h2)
              (by rw [show y + (t - x - y) = t - x by abel]; exact h3)
            exact (sub_eq_zero.mp hd).symm
          · intro hyx
            rw [hyx]; exact (mem_filter.mp hx).2
        rw [if_congr hiff rfl rfl]
        ring
      calc ∑ x ∈ Rhat t, ∑ y ∈ Chat t, (-ghat x y)
          = ∑ x ∈ Rhat t, ∑ y ∈ Chat t, (αhat - (if y = t - x then (1 : ℝ) else 0)) :=
            sum_congr rfl fun x hx => sum_congr rfl fun y hy => hpt x hx y hy
        _ = ∑ x ∈ Rhat t, (αhat * ((Chat t).card : ℝ) - 1) := by
            refine sum_congr rfl fun x hx => ?_
            rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm _ αhat]
            have hmem : t - x ∈ Chat t := by
              have h1 := (mem_filter.mp hx).2
              exact mem_filter.mpr ⟨(mem_product.mp (hAhat_sub h1)).2, by
                simpa only [sub_sub_cancel] using h1⟩
            rw [sum_ite_eq' (Chat t) (t - x), ite_eq_left hmem]
        _ = αhat * ahat t ^ 2 - ahat t := by
            rw [sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
              mul_one, ← hR_card_eq_C t]
            dsimp only [ahat]
            ring
    simp_rw [hinner, sum_sub_distrib, ← mul_sum, hsum_ahat]
    rfl
  have hS0_ge : (1 / 2 : ℝ) * αhat * Ehat ≤
      ∑ t : G, ∑ x ∈ Rhat t, ∑ y ∈ Chat t, (-ghat x y) := by
    rw [hS0_eq]
    have hguard : 2 < αhat ^ 2 * β₁ * β₂hat * N := by
      have h1 : (225 / 256 : ℝ) * α ^ 2 < αhat ^ 2 := by
        have hp := pow_lt_pow_left₀ hαhat_gt_1516 (by positivity) (by decide : 2 ≠ 0)
        have heq : ((15 / 16 : ℝ) * α) ^ 2 = (225 / 256 : ℝ) * α ^ 2 := by ring
        rwa [heq] at hp
      have h3 : (225 / 512 : ℝ) * α ^ 2 * β₂ < αhat ^ 2 * β₂hat := by
        have hmul := mul_lt_mul'' h1 hβ₂hat_gt (by positivity) (by positivity)
        have heq : (225 / 256 : ℝ) * α ^ 2 * ((1 / 2 : ℝ) * β₂) =
            (225 / 512 : ℝ) * α ^ 2 * β₂ := by ring
        rwa [heq] at hmul
      have h2 : (225 / 512 : ℝ) * (α ^ 2 * β₁ * β₂ * N) < αhat ^ 2 * β₁ * β₂hat * N := by
        have hmul := mul_lt_mul_of_pos_right h3 (mul_pos hβ₁_pos hN_pos)
        have heq1 : (225 / 512 : ℝ) * α ^ 2 * β₂ * (β₁ * N) =
            (225 / 512 : ℝ) * (α ^ 2 * β₁ * β₂ * N) := by ring
        have heq2 : αhat ^ 2 * β₂hat * (β₁ * N) = αhat ^ 2 * β₁ * β₂hat * N := by ring
        rwa [heq1, heq2] at hmul
      have h8 : (2 : ℝ) ≤ (225 / 512 : ℝ) * (α ^ 2 * β₁ * β₂ * N) := by linarith only [hH1]
      linarith only [h8, h2]
    have hA_le : (Ahat.card : ℝ) ≤ (1 / 2 : ℝ) * αhat * Ehat := by
      rw [hAhat_eq_prod]
      have h1 : αhat * β₁ * β₂hat * N ^ 2 ≤
          (1 / 2 : ℝ) * αhat ^ 3 * β₁ ^ 2 * β₂hat ^ 2 * N ^ 3 := by
        have hpos : 0 < αhat * β₁ * β₂hat * N ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (1 / 2 : ℝ) *
            (αhat ^ 2 * β₁ * β₂hat * N) by linarith only [hguard]) hpos.le
        have heq : αhat * β₁ * β₂hat * N ^ 2 * ((1 / 2 : ℝ) * (αhat ^ 2 * β₁ * β₂hat * N)) =
            (1 / 2 : ℝ) * αhat ^ 3 * β₁ ^ 2 * β₂hat ^ 2 * N ^ 3 := by ring
        rw [mul_one, heq] at hmul
        exact hmul
      have h2 : (1 / 2 : ℝ) * αhat * (αhat ^ 2 * β₁ ^ 2 * β₂hat ^ 2 * N ^ 3) ≤
          (1 / 2 : ℝ) * αhat * Ehat :=
        mul_le_mul_of_nonneg_left hEhat_ge (by positivity)
      have heq : (1 / 2 : ℝ) * αhat * (αhat ^ 2 * β₁ ^ 2 * β₂hat ^ 2 * N ^ 3) =
          (1 / 2 : ℝ) * αhat ^ 3 * β₁ ^ 2 * β₂hat ^ 2 * N ^ 3 := by ring
      linarith only [h1, h2, heq]
    linarith only [hA_le]
  -- Sub-step 2: Single Cauchy–Schwarz + single `B₂`-Parseval decoupling
  let Jhat : G → G → ℝ := fun y y' =>
    ∑ t : G, (if (t - y, y) ∈ Ahat then (1 : ℝ) else 0) *
      (if (t - y', y') ∈ Ahat then (1 : ℝ) else 0)
  let Sg : G → G → ℝ := fun y y' => ∑ x ∈ B₁, ghat x y * ghat x y'
  have hJhat_nn : ∀ y y', 0 ≤ Jhat y y' := fun y y' =>
    sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hsum_Jhat : ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, Jhat y y' = Ehat := by
    dsimp only [Jhat, Ehat]
    calc ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, ∑ t : G,
            (if (t - y, y) ∈ Ahat then (1 : ℝ) else 0) *
            (if (t - y', y') ∈ Ahat then (1 : ℝ) else 0)
        = ∑ t : G, (∑ y ∈ B₂hat, if (t - y, y) ∈ Ahat then (1 : ℝ) else 0) ^ 2 := by
          calc ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, ∑ t : G, _
              = ∑ y ∈ B₂hat, ∑ t : G, ∑ y' ∈ B₂hat, _ :=
                sum_congr rfl fun _ _ => sum_comm
            _ = ∑ t : G, ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, _ := sum_comm
            _ = ∑ t : G, (∑ y ∈ B₂hat, if (t - y, y) ∈ Ahat then (1 : ℝ) else 0) ^ 2 := by
                refine sum_congr rfl fun t _ => ?_
                rw [sq, sum_mul]
                exact sum_congr rfl fun y _ => (mul_sum _ _ _).symm
      _ = ∑ t : G, ahat t ^ 2 := by
          refine sum_congr rfl fun t _ => ?_
          congr 1
          rw [← sum_filter]
          dsimp only [ahat]
          rw [hR_card_eq_C t, sum_const, nsmul_eq_mul, mul_one]
  clear_value Ehat
  let bB₂ : G → ℝ := fun z => (if z ∈ B₂ then (1 : ℝ) else 0) - β₂
  set Err₁ : ℝ := ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, ∑ t : G, ∑ x : G,
    ((if (t - y, y) ∈ Ahat then (1 : ℝ) else 0) *
      (if (t - y', y') ∈ Ahat then (1 : ℝ) else 0)) *
    ((if x ∈ B₁ then (1 : ℝ) else 0) * ghat x y * ghat x y') * bB₂ (t - x)
  have hCS_step : αhat ^ 2 * Ehat ^ 2 / (4 * (Ahat.card : ℝ)) ≤
      β₂ * (∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, Jhat y y' * Sg y y') + Err₁ := by
    have hS0_sq : (1 / 4 : ℝ) * αhat ^ 2 * Ehat ^ 2 ≤
        (Ahat.card : ℝ) * ∑ t : G, ∑ x ∈ Rhat t, (∑ y ∈ Chat t, ghat x y) ^ 2 := by
      set Ssig : Finset (Σ _t : G, G) := univ.sigma Rhat
      have hSsig_card : (Ssig.card : ℝ) = (Ahat.card : ℝ) := by
        rw [card_sigma, Nat.cast_sum]
        exact hsum_ahat
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Ssig (fun _ => (1 : ℝ))
        (fun tx => ∑ y ∈ Chat tx.1, (-ghat tx.2 y))
      simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hSsig_card] at hcs
      have hL_eq : ∑ tx ∈ Ssig, ∑ y ∈ Chat tx.1, (-ghat tx.2 y) =
          ∑ t : G, ∑ x ∈ Rhat t, ∑ y ∈ Chat t, (-ghat x y) :=
        (sum_sigma' (univ : Finset G) Rhat fun t x => ∑ y ∈ Chat t, (-ghat x y)).symm
      have hR_eq : ∑ tx ∈ Ssig, (∑ y ∈ Chat tx.1, (-ghat tx.2 y)) ^ 2 =
          ∑ t : G, ∑ x ∈ Rhat t, (∑ y ∈ Chat t, ghat x y) ^ 2 := by
        rw [← sum_sigma' (univ : Finset G) Rhat fun t x => (∑ y ∈ Chat t, (-ghat x y)) ^ 2]
        refine sum_congr rfl fun t _ => sum_congr rfl fun x _ => ?_
        rw [sum_neg_distrib, neg_sq]
      rw [hL_eq, hR_eq] at hcs
      have hsq_ge : (1 / 4 : ℝ) * αhat ^ 2 * Ehat ^ 2 ≤
          (∑ t : G, ∑ x ∈ Rhat t, ∑ y ∈ Chat t, (-ghat x y)) ^ 2 := by
        have hpow := pow_le_pow_left₀ (by positivity) hS0_ge 2
        have heq : ((1 / 2 : ℝ) * αhat * Ehat) ^ 2 = (1 / 4 : ℝ) * αhat ^ 2 * Ehat ^ 2 := by ring
        rwa [heq] at hpow
      exact hsq_ge.trans hcs
    have hdrop : ∑ t : G, ∑ x ∈ Rhat t, (∑ y ∈ Chat t, ghat x y) ^ 2 ≤
        ∑ t : G, ∑ x : G, (if x ∈ B₁ then (1 : ℝ) else 0) *
          (if t - x ∈ B₂ then (1 : ℝ) else 0) * (∑ y ∈ Chat t, ghat x y) ^ 2 := by
      refine sum_le_sum fun t _ => ?_
      have hsub_R : Rhat t ⊆ univ := subset_univ _
      calc ∑ x ∈ Rhat t, (∑ y ∈ Chat t, ghat x y) ^ 2
          = ∑ x ∈ Rhat t, (if x ∈ B₁ then (1 : ℝ) else 0) *
              (if t - x ∈ B₂ then (1 : ℝ) else 0) * (∑ y ∈ Chat t, ghat x y) ^ 2 := by
            refine sum_congr rfl fun x hx => ?_
            have hxB₁ : x ∈ B₁ := (mem_filter.mp hx).1
            have htxB₂ : t - x ∈ B₂ :=
              hhat_sub (mem_product.mp (hAhat_sub (mem_filter.mp hx).2)).2
            rw [ite_eq_left hxB₁, ite_eq_left htxB₂, one_mul, one_mul]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub_R fun x _ _ => by
            have h1 : (0 : ℝ) ≤ if x ∈ B₁ then 1 else 0 := by split_ifs <;> norm_num
            have h2 : (0 : ℝ) ≤ if t - x ∈ B₂ then 1 else 0 := by split_ifs <;> norm_num
            exact mul_nonneg (mul_nonneg h1 h2) (sq_nonneg _)
    have hexpand : ∑ t : G, ∑ x : G, (if x ∈ B₁ then (1 : ℝ) else 0) *
          (if t - x ∈ B₂ then (1 : ℝ) else 0) * (∑ y ∈ Chat t, ghat x y) ^ 2 =
        β₂ * (∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, Jhat y y' * Sg y y') + Err₁ := by
      have hsq_C : ∀ t x, (∑ y ∈ Chat t, ghat x y) ^ 2 =
          ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat,
            ((if (t - y, y) ∈ Ahat then (1 : ℝ) else 0) *
              (if (t - y', y') ∈ Ahat then (1 : ℝ) else 0)) * (ghat x y * ghat x y') := by
        intro t x
        have h1 : ∑ y ∈ Chat t, ghat x y =
            ∑ y ∈ B₂hat, (if (t - y, y) ∈ Ahat then (1 : ℝ) else 0) * ghat x y := by
          dsimp only [Chat]
          symm
          rw [← sum_subset (filter_subset (fun y => (t - y, y) ∈ Ahat) B₂hat)]
          · exact sum_congr rfl fun y hy => by rw [ite_eq_left (mem_filter.mp hy).2, one_mul]
          · intro y hy hnot
            rw [ite_eq_right (fun h => hnot (mem_filter.mpr ⟨hy, h⟩)), zero_mul]
        rw [h1, sq, sum_mul]
        refine sum_congr rfl fun y _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun y' _ => by ring
      have hsplit_B₂ : ∀ t x, (if t - x ∈ B₂ then (1 : ℝ) else 0) = β₂ + bB₂ (t - x) := by
        intro t x; dsimp only [bB₂]; ring
      simp_rw [hsplit_B₂, hsq_C]
      have hrearr : ∀ (w : G → G → ℝ),
          ∑ t : G, ∑ x : G, (if x ∈ B₁ then (1 : ℝ) else 0) * w t x *
            (∑ y ∈ B₂hat, ∑ y' ∈ B₂hat,
              ((if (t - y, y) ∈ Ahat then (1 : ℝ) else 0) *
                (if (t - y', y') ∈ Ahat then (1 : ℝ) else 0)) *
                (ghat x y * ghat x y')) =
          ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, ∑ t : G, ∑ x : G,
            ((if (t - y, y) ∈ Ahat then (1 : ℝ) else 0) *
              (if (t - y', y') ∈ Ahat then (1 : ℝ) else 0)) *
            ((if x ∈ B₁ then (1 : ℝ) else 0) * ghat x y * ghat x y') * w t x := by
        intro w
        have h1 : ∀ t x, (if x ∈ B₁ then (1 : ℝ) else 0) * w t x *
            (∑ y ∈ B₂hat, ∑ y' ∈ B₂hat,
              ((if (t - y, y) ∈ Ahat then (1 : ℝ) else 0) *
                (if (t - y', y') ∈ Ahat then (1 : ℝ) else 0)) *
                (ghat x y * ghat x y')) =
            ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat,
              ((if (t - y, y) ∈ Ahat then (1 : ℝ) else 0) *
                (if (t - y', y') ∈ Ahat then (1 : ℝ) else 0)) *
              ((if x ∈ B₁ then (1 : ℝ) else 0) * ghat x y * ghat x y') * w t x := by
          intro t x
          simp_rw [mul_sum]
          exact sum_congr rfl fun y _ => sum_congr rfl fun y' _ => by ring
        simp_rw [h1]
        calc ∑ t : G, ∑ x : G, ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, _
            = ∑ t : G, ∑ y ∈ B₂hat, ∑ x : G, ∑ y' ∈ B₂hat, _ :=
              sum_congr rfl fun _ _ => sum_comm
          _ = ∑ y ∈ B₂hat, ∑ t : G, ∑ x : G, ∑ y' ∈ B₂hat, _ := sum_comm
          _ = ∑ y ∈ B₂hat, ∑ t : G, ∑ y' ∈ B₂hat, ∑ x : G, _ :=
              sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
          _ = ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, ∑ t : G, ∑ x : G, _ :=
              sum_congr rfl fun _ _ => sum_comm
      let S_in : G → G → ℝ := fun t x =>
        ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat,
          ((if (t - y, y) ∈ Ahat then (1 : ℝ) else 0) *
            (if (t - y', y') ∈ Ahat then (1 : ℝ) else 0)) * (ghat x y * ghat x y')
      calc ∑ t : G, ∑ x : G, (if x ∈ B₁ then (1 : ℝ) else 0) * (β₂ + bB₂ (t - x)) * S_in t x
          = ∑ t : G, ∑ x : G, ((if x ∈ B₁ then (1 : ℝ) else 0) * β₂ * S_in t x +
              (if x ∈ B₁ then (1 : ℝ) else 0) * bB₂ (t - x) * S_in t x) :=
            sum_congr rfl fun t _ => sum_congr rfl fun x _ => by ring
        _ = (∑ t : G, ∑ x : G, (if x ∈ B₁ then (1 : ℝ) else 0) * β₂ * S_in t x) +
            (∑ t : G, ∑ x : G, (if x ∈ B₁ then (1 : ℝ) else 0) * bB₂ (t - x) * S_in t x) := by
            simp_rw [sum_add_distrib]
        _ = β₂ * (∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, Jhat y y' * Sg y y') + Err₁ := by
            rw [hrearr (fun _ _ => β₂), hrearr (fun t x => bB₂ (t - x))]
            congr 1
            rw [mul_sum]
            refine sum_congr rfl fun y _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun y' _ => ?_
            dsimp only [Jhat, Sg]
            have hSg : ∑ x : G, (if x ∈ B₁ then (1 : ℝ) else 0) * ghat x y * ghat x y' =
                ∑ x ∈ B₁, ghat x y * ghat x y' := by
              rw [← sum_subset (subset_univ B₁)]
              · exact sum_congr rfl fun x hx => by rw [ite_eq_left hx, one_mul]
              · intro x _ hx; rw [ite_eq_right hx, zero_mul, zero_mul]
            calc ∑ t : G, ∑ x : G,
                    ((if (t - y, y) ∈ Ahat then (1 : ℝ) else 0) *
                      (if (t - y', y') ∈ Ahat then (1 : ℝ) else 0)) *
                    ((if x ∈ B₁ then (1 : ℝ) else 0) * ghat x y * ghat x y') * β₂
                = β₂ * ∑ t : G,
                    ((if (t - y, y) ∈ Ahat then (1 : ℝ) else 0) *
                      (if (t - y', y') ∈ Ahat then (1 : ℝ) else 0)) *
                    ∑ x : G, (if x ∈ B₁ then (1 : ℝ) else 0) * ghat x y * ghat x y' := by
                  rw [mul_sum]
                  refine sum_congr rfl fun t _ => ?_
                  rw [mul_sum, mul_sum]
                  exact sum_congr rfl fun x _ => by ring
              _ = _ := by rw [hSg, ← sum_mul]
    rw [div_le_iff₀ (by positivity)]
    have h1 := hS0_sq.trans
      (mul_le_mul_of_nonneg_left (hdrop.trans hexpand.le) hAhat_pos.le)
    linarith
  have hErr₁_le : |Err₁| ≤ αhat ^ 2 * Ehat ^ 2 / (8 * (Ahat.card : ℝ)) := by
    have hErr₁_bound : |Err₁| ≤
        η * N * Real.sqrt m₁ * (B₂hat.card : ℝ) * Real.sqrt Ehat := by
      have hpair : ∀ y ∈ B₂hat, ∀ y' ∈ B₂hat,
          |∑ t : G, ∑ x : G,
            ((if (t - y, y) ∈ Ahat then (1 : ℝ) else 0) *
              (if (t - y', y') ∈ Ahat then (1 : ℝ) else 0)) *
            ((if x ∈ B₁ then (1 : ℝ) else 0) * ghat x y * ghat x y') * bB₂ (t - x)| ≤
          η * N * Real.sqrt m₁ * Real.sqrt (Jhat y y') := by
        intro y _ y' _
        have hbil := abs_sum_bilinear_sub_le p m hη_nn hu₂
          (fun t => (if (t - y, y) ∈ Ahat then (1 : ℝ) else 0) *
            (if (t - y', y') ∈ Ahat then (1 : ℝ) else 0))
          (fun x => (if x ∈ B₁ then (1 : ℝ) else 0) * ghat x y * ghat x y')
        dsimp only at hbil
        rw [← hN_def, ← hm₂_def, ← hβ₂_def] at hbil
        have hφ2 : ∑ t : G, ((if (t - y, y) ∈ Ahat then (1 : ℝ) else 0) *
            (if (t - y', y') ∈ Ahat then (1 : ℝ) else 0)) ^ 2 = Jhat y y' := by
          dsimp only [Jhat]
          exact sum_congr rfl fun t _ => by split_ifs <;> norm_num
        have hψ2 : ∑ x : G, ((if x ∈ B₁ then (1 : ℝ) else 0) * ghat x y * ghat x y') ^ 2 ≤
            m₁ := by
          calc ∑ x : G, ((if x ∈ B₁ then (1 : ℝ) else 0) * ghat x y * ghat x y') ^ 2
              ≤ ∑ x : G, if x ∈ B₁ then (1 : ℝ) else 0 := by
                refine sum_le_sum fun x _ => ?_
                by_cases hx : x ∈ B₁
                · rw [ite_eq_left hx, one_mul]
                  have h1 : |ghat x y * ghat x y'| ≤ 1 := by
                    rw [abs_mul]
                    exact (mul_le_of_le_one_left (abs_nonneg _) (hghat_abs x y)).trans
                      (hghat_abs x y')
                  have hsq : |ghat x y * ghat x y'| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) h1
                  rwa [sq_abs] at hsq
                · rw [ite_eq_right hx]; norm_num
            _ = m₁ := by rw [sum_boole, filter_mem_eq_inter, univ_inter, ← hm₁_def]
        rw [hφ2] at hbil
        have hsqrt_ψ : Real.sqrt (∑ x : G, ((if x ∈ B₁ then (1 : ℝ) else 0) *
            ghat x y * ghat x y') ^ 2) ≤ Real.sqrt m₁ := Real.sqrt_le_sqrt hψ2
        calc _ ≤ η * N * Real.sqrt (Jhat y y') * Real.sqrt m₁ :=
              hbil.trans (mul_le_mul_of_nonneg_left hsqrt_ψ (by positivity))
          _ = η * N * Real.sqrt m₁ * Real.sqrt (Jhat y y') := by ring
      have hsum_sqrt : ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, Real.sqrt (Jhat y y') ≤
          (B₂hat.card : ℝ) * Real.sqrt Ehat := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (B₂hat ×ˢ B₂hat) (fun _ => (1 : ℝ))
          (fun q => Real.sqrt (Jhat q.1 q.2))
        simp only [one_mul, one_pow, sum_const, card_product, Nat.cast_mul, nsmul_eq_mul,
          mul_one] at hcs
        have hsq_r : ∑ q ∈ B₂hat ×ˢ B₂hat, (Real.sqrt (Jhat q.1 q.2)) ^ 2 = Ehat := by
          rw [sum_product]
          calc ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, (Real.sqrt (Jhat y y')) ^ 2
              = ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, Jhat y y' :=
                sum_congr rfl fun y _ => sum_congr rfl fun y' _ =>
                  Real.sq_sqrt (hJhat_nn y y')
            _ = Ehat := hsum_Jhat
        rw [sum_product, hsq_r] at hcs
        have h1 := Real.sqrt_le_sqrt hcs
        rw [Real.sqrt_sq (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Real.sqrt_nonneg _),
          Real.sqrt_mul (mul_nonneg hhat_pos.le hhat_pos.le), Real.sqrt_mul_self hhat_pos.le] at h1
        exact h1
      calc |Err₁|
          ≤ ∑ y ∈ B₂hat, |∑ y' ∈ B₂hat, _| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, |∑ t : G, ∑ x : G, _| :=
            sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
        _ ≤ ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, η * N * Real.sqrt m₁ * Real.sqrt (Jhat y y') :=
            sum_le_sum fun y hy => sum_le_sum fun y' hy' => hpair y hy y' hy'
        _ = η * N * Real.sqrt m₁ * ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, Real.sqrt (Jhat y y') := by
            simp_rw [← mul_sum]
        _ ≤ η * N * Real.sqrt m₁ * ((B₂hat.card : ℝ) * Real.sqrt Ehat) :=
            mul_le_mul_of_nonneg_left hsum_sqrt (by positivity)
        _ = _ := by ring
    -- Compare `η * N * √m₁ * |B₂hat| * √Ehat ≤ αhat² * Ehat² / (8 * |Ahat|)`
    rw [le_div_iff₀ (mul_pos (by norm_num) hAhat_pos)]
    have hsqrt_m1 : Real.sqrt m₁ = Real.sqrt β₁ * Real.sqrt N := by
      rw [hm1_eq, Real.sqrt_mul hβ₁_pos.le]
    have hsqrt_E : αhat * β₁ * β₂hat * N * Real.sqrt N ≤ Real.sqrt Ehat := by
      have h1 := Real.sqrt_le_sqrt hEhat_ge
      have h2 : Real.sqrt (αhat ^ 2 * β₁ ^ 2 * β₂hat ^ 2 * N ^ 3) =
          αhat * β₁ * β₂hat * N * Real.sqrt N := by
        have h3 : αhat ^ 2 * β₁ ^ 2 * β₂hat ^ 2 * N ^ 3 =
            (αhat * β₁ * β₂hat * N) ^ 2 * N := by ring
        rw [h3, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      rwa [h2] at h1
    have hη_bound : 8 * η ≤ αhat ^ 4 * β₁ * Real.sqrt β₁ * β₂hat := by
      have hsqrt_prod : Real.sqrt (β₁ * β₂) = Real.sqrt β₁ * Real.sqrt β₂ :=
        Real.sqrt_mul hβ₁_pos.le β₂
      have hsqrt_β₂_le : Real.sqrt β₂ ≤ 1 := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hβ₂_le
      have hα6_le : α ^ 6 ≤ α ^ 4 := pow_le_pow_of_le_one hα_pos.le hα_le (by decide)
      have hη_1 : 8 * η ≤ (2 : ℝ) ^ (-21 : ℤ) * α ^ 4 * β₁ * Real.sqrt β₁ * β₂ := by
        rw [hsqrt_prod] at hH2
        have hmul8 : 8 * η ≤ (2 : ℝ) ^ (-21 : ℤ) * α ^ 6 * (β₁ * β₂) *
            (Real.sqrt β₁ * Real.sqrt β₂) := by
          have h8 : (8 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) = (2 : ℝ) ^ (-21 : ℤ) := by norm_num
          have h1 := mul_le_mul_of_nonneg_left hH2 (by norm_num : (0 : ℝ) ≤ 8)
          calc 8 * η ≤ 8 * ((2 : ℝ) ^ (-24 : ℤ) * α ^ 6 * (β₁ * β₂) *
                (Real.sqrt β₁ * Real.sqrt β₂)) := h1
            _ = ((8 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)) * α ^ 6 * (β₁ * β₂) *
                (Real.sqrt β₁ * Real.sqrt β₂) := by ring
            _ = (2 : ℝ) ^ (-21 : ℤ) * α ^ 6 * (β₁ * β₂) *
                (Real.sqrt β₁ * Real.sqrt β₂) := by rw [h8]
        have hdrop_sq : α ^ 6 * (β₁ * β₂) * (Real.sqrt β₁ * Real.sqrt β₂) ≤
            α ^ 4 * β₁ * Real.sqrt β₁ * β₂ := by
          have h1 : α ^ 6 * Real.sqrt β₂ ≤ α ^ 4 * 1 :=
            mul_le_mul hα6_le hsqrt_β₂_le (Real.sqrt_nonneg _) (by positivity)
          have hpos : 0 ≤ β₁ * Real.sqrt β₁ * β₂ := by positivity
          have hmul := mul_le_mul_of_nonneg_right h1 hpos
          calc α ^ 6 * (β₁ * β₂) * (Real.sqrt β₁ * Real.sqrt β₂)
              = (α ^ 6 * Real.sqrt β₂) * (β₁ * Real.sqrt β₁ * β₂) := by ring
            _ ≤ (α ^ 4 * 1) * (β₁ * Real.sqrt β₁ * β₂) := hmul
            _ = α ^ 4 * β₁ * Real.sqrt β₁ * β₂ := by ring
        have h21_pos : (0 : ℝ) < (2 : ℝ) ^ (-21 : ℤ) := by norm_num
        calc 8 * η ≤ (2 : ℝ) ^ (-21 : ℤ) * (α ^ 6 * (β₁ * β₂) * (Real.sqrt β₁ * Real.sqrt β₂)) := by
              linarith only [hmul8]
          _ ≤ (2 : ℝ) ^ (-21 : ℤ) * (α ^ 4 * β₁ * Real.sqrt β₁ * β₂) :=
              mul_le_mul_of_nonneg_left hdrop_sq h21_pos.le
          _ = (2 : ℝ) ^ (-21 : ℤ) * α ^ 4 * β₁ * Real.sqrt β₁ * β₂ := by ring
      have hαhat4 : (1 / 2 : ℝ) * α ^ 4 < αhat ^ 4 := by
        have h1 : ((15 / 16 : ℝ) * α) ^ 4 < αhat ^ 4 :=
          pow_lt_pow_left₀ hαhat_gt_1516 (by positivity) (by decide)
        have h2 : (1 / 2 : ℝ) < (15 / 16 : ℝ) ^ 4 := by norm_num
        have h3 : 0 < α ^ 4 := by positivity
        have h4 := mul_lt_mul_of_pos_right h2 h3
        rw [mul_pow] at h1
        exact h4.trans h1
      have h21_lt : (2 : ℝ) ^ (-21 : ℤ) < 1 / 4 := by norm_num
      have hpos_b : 0 < β₁ * Real.sqrt β₁ := by positivity
      have hmain_gt : (1 / 4 : ℝ) * α ^ 4 * β₂ < αhat ^ 4 * β₂hat := by
        have hmul := mul_lt_mul'' hαhat4 hβ₂hat_gt (by positivity) (by positivity)
        have heq : (1 / 2 : ℝ) * α ^ 4 * ((1 / 2 : ℝ) * β₂) = (1 / 4 : ℝ) * α ^ 4 * β₂ := by ring
        rwa [heq] at hmul
      have hstep1 : (2 : ℝ) ^ (-21 : ℤ) * α ^ 4 * β₁ * Real.sqrt β₁ * β₂ ≤
          (1 / 4 : ℝ) * α ^ 4 * β₂ * (β₁ * Real.sqrt β₁) := by
        have h1 := mul_le_mul_of_nonneg_right h21_lt.le
          (show 0 ≤ α ^ 4 * β₁ * Real.sqrt β₁ * β₂ by positivity)
        calc (2 : ℝ) ^ (-21 : ℤ) * α ^ 4 * β₁ * Real.sqrt β₁ * β₂
            = (2 : ℝ) ^ (-21 : ℤ) * (α ^ 4 * β₁ * Real.sqrt β₁ * β₂) := by ring
          _ ≤ (1 / 4 : ℝ) * (α ^ 4 * β₁ * Real.sqrt β₁ * β₂) := h1
          _ = (1 / 4 : ℝ) * α ^ 4 * β₂ * (β₁ * Real.sqrt β₁) := by ring
      have hstep2 := mul_lt_mul_of_pos_right hmain_gt hpos_b
      have heq : αhat ^ 4 * β₂hat * (β₁ * Real.sqrt β₁) = αhat ^ 4 * β₁ * Real.sqrt β₁ * β₂hat := by
        ring
      exact hη_1.trans (hstep1.trans (hstep2.trans_eq heq).le)
    have hprod_id : η * N * Real.sqrt m₁ * (B₂hat.card : ℝ) * Real.sqrt Ehat *
        (8 * (Ahat.card : ℝ)) =
        (8 * η) * (αhat * β₁ * β₂hat ^ 2 * N ^ 4 * Real.sqrt β₁ * Real.sqrt N) *
        Real.sqrt Ehat := by
      rw [hsqrt_m1, hAhat_eq_prod, hhat_eq]
      ring
    have hE_cube : αhat ^ 5 * β₁ ^ 3 * β₂hat ^ 3 *
        N ^ 4 * Real.sqrt N * Real.sqrt Ehat ≤ αhat ^ 2 * Ehat ^ 2 := by
      have h1 : αhat ^ 3 * β₁ ^ 3 * β₂hat ^ 3 * N ^ 4 * Real.sqrt N ≤
          Ehat * Real.sqrt Ehat := by
        have hmul := mul_le_mul hEhat_ge hsqrt_E (by positivity) hEhat_pos.le
        have heq : (αhat ^ 2 * β₁ ^ 2 * β₂hat ^ 2 * N ^ 3) *
            (αhat * β₁ * β₂hat * N * Real.sqrt N) =
            αhat ^ 3 * β₁ ^ 3 * β₂hat ^ 3 * N ^ 4 * Real.sqrt N := by ring
        rwa [heq] at hmul
      have hsq : Ehat * Real.sqrt Ehat * Real.sqrt Ehat = Ehat ^ 2 := by
        rw [mul_assoc, Real.mul_self_sqrt hEhat_pos.le, sq]
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1 (sq_nonneg αhat)) (Real.sqrt_nonneg Ehat)
      calc αhat ^ 5 * β₁ ^ 3 * β₂hat ^ 3 * N ^ 4 * Real.sqrt N * Real.sqrt Ehat
          = αhat ^ 2 * (αhat ^ 3 * β₁ ^ 3 * β₂hat ^ 3 * N ^ 4 * Real.sqrt N) * Real.sqrt Ehat := by
            ring
        _ ≤ αhat ^ 2 * (Ehat * Real.sqrt Ehat) * Real.sqrt Ehat := hmul
        _ = αhat ^ 2 * (Ehat * Real.sqrt Ehat * Real.sqrt Ehat) := by ring
        _ = αhat ^ 2 * Ehat ^ 2 := by rw [hsq]
    have hstep : (8 * η) * (αhat * β₁ * β₂hat ^ 2 * N ^ 4 * Real.sqrt β₁ * Real.sqrt N) *
        Real.sqrt Ehat ≤
        αhat ^ 5 * β₁ ^ 3 * β₂hat ^ 3 * N ^ 4 * Real.sqrt N * Real.sqrt Ehat := by
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hη_bound
          (show 0 ≤ αhat * β₁ * β₂hat ^ 2 * N ^ 4 * Real.sqrt β₁ * Real.sqrt N by
            positivity))
        (Real.sqrt_nonneg Ehat)
      have hsqb : Real.sqrt β₁ * Real.sqrt β₁ = β₁ := Real.mul_self_sqrt hβ₁_pos.le
      have heq : (αhat ^ 4 * β₁ * Real.sqrt β₁ * β₂hat) *
          (αhat * β₁ * β₂hat ^ 2 * N ^ 4 * Real.sqrt β₁ * Real.sqrt N) * Real.sqrt Ehat =
          αhat ^ 5 * β₁ ^ 3 * β₂hat ^ 3 * N ^ 4 * Real.sqrt N * Real.sqrt Ehat := by
        calc _ = αhat ^ 5 * β₁ ^ 2 * (Real.sqrt β₁ * Real.sqrt β₁) * β₂hat ^ 3 *
              N ^ 4 * Real.sqrt N * Real.sqrt Ehat := by ring
          _ = _ := by rw [hsqb]; ring
      exact hmul.trans_eq heq
    have hmul_Err := mul_le_mul_of_nonneg_right hErr₁_bound
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hAhat_pos.le)
    exact hmul_Err.trans ((hprod_id ▸ hstep).trans hE_cube)
  have hJS_ge : αhat * Ehat ^ 2 / (8 * β₁ * β₂ ^ 2 * N ^ 2) ≤
      ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, Jhat y y' * Sg y y' := by
    have hErr_le : Err₁ ≤ αhat ^ 2 * Ehat ^ 2 / (8 * (Ahat.card : ℝ)) :=
      (le_abs_self Err₁).trans hErr₁_le
    have hβ₂_mul : αhat ^ 2 * Ehat ^ 2 / (8 * (Ahat.card : ℝ)) ≤
        β₂ * (∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, Jhat y y' * Sg y y') := by
      have hhalf : αhat ^ 2 * Ehat ^ 2 / (4 * (Ahat.card : ℝ)) -
          αhat ^ 2 * Ehat ^ 2 / (8 * (Ahat.card : ℝ)) =
          αhat ^ 2 * Ehat ^ 2 / (8 * (Ahat.card : ℝ)) := by ring
      linarith only [hCS_step, hErr_le, hhalf]
    have hdiv : αhat ^ 2 * Ehat ^ 2 / (8 * β₂ * (Ahat.card : ℝ)) ≤
        ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, Jhat y y' * Sg y y' := by
      rw [div_le_iff₀ (mul_pos (mul_pos (by norm_num) hβ₂_pos) hAhat_pos)]
      have h1 := (div_le_iff₀ (mul_pos (by norm_num) hAhat_pos)).mp hβ₂_mul
      linarith only [h1]
    have hA_ub : (Ahat.card : ℝ) ≤ αhat * β₁ * β₂ * N ^ 2 := by
      rw [hAhat_eq_prod]
      have hmul := mul_le_mul_of_nonneg_left hβ₂hat_le (show 0 ≤ αhat * β₁ by positivity)
      have hmul2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg N)
      exact hmul2
    have hden_le : 8 * β₂ * (Ahat.card : ℝ) ≤ 8 * αhat * β₁ * β₂ ^ 2 * N ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hA_ub (show 0 ≤ 8 * β₂ by positivity)
      have heq : 8 * β₂ * (αhat * β₁ * β₂ * N ^ 2) = 8 * αhat * β₁ * β₂ ^ 2 * N ^ 2 := by ring
      rwa [heq] at h1
    have hcmp : αhat ^ 2 * Ehat ^ 2 / (8 * αhat * β₁ * β₂ ^ 2 * N ^ 2) ≤
        αhat ^ 2 * Ehat ^ 2 / (8 * β₂ * (Ahat.card : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity)
        (mul_pos (mul_pos (by norm_num) hβ₂_pos) hAhat_pos) hden_le
    have hsimp : αhat ^ 2 * Ehat ^ 2 / (8 * αhat * β₁ * β₂ ^ 2 * N ^ 2) =
        αhat * Ehat ^ 2 / (8 * β₁ * β₂ ^ 2 * N ^ 2) := by
      field_simp [hαhat_pos.ne', hβ₁_pos.ne', hβ₂_pos.ne', hN_pos.ne']
    exact (hsimp ▸ hcmp).trans hdiv
  exact ⟨by rwa [hsum_Jhat], by rwa [hsum_Jhat]⟩

private lemma sq_inc_branch4_extract (p m : ℕ) [NeZero p]
    {B₁ B₂ B₂hat : Finset (Fin m → ZMod p)} (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty)
    (hhat_sub : B₂hat ⊆ B₂) (hhat_ne : B₂hat.Nonempty)
    {A : Finset ((Fin m → ZMod p) × (Fin m → ZMod p))} (_hsub : A ⊆ B₁ ×ˢ B₂) (hA : A.Nonempty)
    {η : ℝ} (hη_nn : 0 ≤ η) (hu₁ : IsFourierUniform p m B₁ η)
    (hH2 :
      let N : ℝ := (p : ℝ) ^ m
      let β₁ : ℝ := (B₁.card : ℝ) / N
      let β₂ : ℝ := (B₂.card : ℝ) / N
      let α : ℝ := (A.card : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ))
      η ≤ (2 : ℝ) ^ (-24 : ℤ) * α ^ 6 * (β₁ * β₂) * Real.sqrt (β₁ * β₂))
    (hαhat_gt :
      let α : ℝ := (A.card : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ))
      let Ahat := A.filter fun q => q.1 ∈ B₁ ∧ q.2 ∈ B₂hat
      let αhat : ℝ := (Ahat.card : ℝ) / ((B₁.card : ℝ) * (B₂hat.card : ℝ))
      α - (2 : ℝ) ^ (-11 : ℤ) * α ^ 2 < αhat)
    (hαhat_lt :
      let α : ℝ := (A.card : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ))
      let Ahat := A.filter fun q => q.1 ∈ B₁ ∧ q.2 ∈ B₂hat
      let αhat : ℝ := (Ahat.card : ℝ) / ((B₁.card : ℝ) * (B₂hat.card : ℝ))
      αhat < α + (2 : ℝ) ^ (-11 : ℤ) * α ^ 2)
    (hαhat_gt_1516 :
      let α : ℝ := (A.card : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ))
      let Ahat := A.filter fun q => q.1 ∈ B₁ ∧ q.2 ∈ B₂hat
      let αhat : ℝ := (Ahat.card : ℝ) / ((B₁.card : ℝ) * (B₂hat.card : ℝ))
      (15 / 16 : ℝ) * α < αhat)
    (hP1 :
      let α : ℝ := (A.card : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ))
      ∀ y ∈ B₂hat,
        (1 / 2 : ℝ) * α * (B₁.card : ℝ) < ((B₁.filter fun x => (x, y) ∈ A).card : ℝ) ∧
        (α - (2 : ℝ) ^ (-7 : ℤ) * α ^ 2) * (B₁.card : ℝ) ≤
          ((B₁.filter fun x => (x, y) ∈ A).card : ℝ) ∧
        ((B₁.filter fun x => (x, y) ∈ A).card : ℝ) < 2 * α * (B₁.card : ℝ))
    (hEhat_gt_225 :
      let N : ℝ := (p : ℝ) ^ m
      let β₁ : ℝ := (B₁.card : ℝ) / N
      let β₂ : ℝ := (B₂.card : ℝ) / N
      let α : ℝ := (A.card : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ))
      let Ahat := A.filter fun q => q.1 ∈ B₁ ∧ q.2 ∈ B₂hat
      let Jhat : (Fin m → ZMod p) → (Fin m → ZMod p) → ℝ := fun y y' =>
        ∑ t : Fin m → ZMod p, (if (t - y, y) ∈ Ahat then (1 : ℝ) else 0) *
          (if (t - y', y') ∈ Ahat then (1 : ℝ) else 0)
      (225 / 1024 : ℝ) * α ^ 2 * β₁ ^ 2 * β₂ ^ 2 * N ^ 3 <
        ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, Jhat y y')
    (hJS_ge :
      let N : ℝ := (p : ℝ) ^ m
      let β₁ : ℝ := (B₁.card : ℝ) / N
      let β₂ : ℝ := (B₂.card : ℝ) / N
      let Ahat := A.filter fun q => q.1 ∈ B₁ ∧ q.2 ∈ B₂hat
      let αhat : ℝ := (Ahat.card : ℝ) / ((B₁.card : ℝ) * (B₂hat.card : ℝ))
      let ghat : (Fin m → ZMod p) → (Fin m → ZMod p) → ℝ := fun x y =>
        (if (x, y) ∈ Ahat then (1 : ℝ) else 0) -
          αhat * (if x ∈ B₁ then (1 : ℝ) else 0) * (if y ∈ B₂hat then (1 : ℝ) else 0)
      let Jhat : (Fin m → ZMod p) → (Fin m → ZMod p) → ℝ := fun y y' =>
        ∑ t : Fin m → ZMod p, (if (t - y, y) ∈ Ahat then (1 : ℝ) else 0) *
          (if (t - y', y') ∈ Ahat then (1 : ℝ) else 0)
      let Ehat : ℝ := ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, Jhat y y'
      αhat * Ehat ^ 2 / (8 * β₁ * β₂ ^ 2 * N ^ 2) ≤
        ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, Jhat y y' * (∑ x ∈ B₁, ghat x y * ghat x y')) :
    let α : ℝ := (A.card : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ))
    ∃ (B₁' B₂' : Finset (Fin m → ZMod p)),
      B₁' ⊆ B₁ ∧ B₂' ⊆ B₂ ∧ B₁'.Nonempty ∧ B₂'.Nonempty ∧
      α + (2 : ℝ) ^ (-11 : ℤ) * α ^ 2 ≤
        ((A.filter fun q => q.1 ∈ B₁' ∧ q.2 ∈ B₂').card : ℝ) /
          ((B₁'.card : ℝ) * (B₂'.card : ℝ)) ∧
      (1 / 2 : ℝ) * α ≤ (B₁'.card : ℝ) / (B₁.card : ℝ) ∧
      (2 : ℝ) ^ (-25 : ℤ) * α ^ 5 ≤ (B₂'.card : ℝ) / (B₂.card : ℝ) := by
  classical
  dsimp only at hH2 hαhat_gt hαhat_lt hαhat_gt_1516 hP1 hEhat_gt_225 hJS_ge ⊢
  let G := Fin m → ZMod p
  set N : ℝ := (p : ℝ) ^ m with hN_def
  set m₁ : ℝ := (B₁.card : ℝ)
  set m₂ : ℝ := (B₂.card : ℝ)
  set β₁ : ℝ := m₁ / N with hβ₁_def
  set β₂ : ℝ := m₂ / N
  set α : ℝ := (A.card : ℝ) / (m₁ * m₂)
  have hN_pos : 0 < N := pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))) m
  have hm₁ : 0 < m₁ := Nat.cast_pos.mpr hB₁.card_pos
  have hm₂ : 0 < m₂ := Nat.cast_pos.mpr hB₂.card_pos
  have hβ₁_pos : 0 < β₁ := div_pos hm₁ hN_pos
  have hβ₂_pos : 0 < β₂ := div_pos hm₂ hN_pos
  have hβ₁_le : β₁ ≤ 1 := by
    refine (div_le_one hN_pos).mpr ?_
    dsimp only [m₁, N]; rw [← card_vec_zmod p m]; exact Nat.cast_le.mpr (card_le_univ B₁)
  have hβ₂_le : β₂ ≤ 1 := by
    refine (div_le_one hN_pos).mpr ?_
    dsimp only [m₂, N]; rw [← card_vec_zmod p m]; exact Nat.cast_le.mpr (card_le_univ B₂)
  have hα_pos : 0 < α := div_pos (Nat.cast_pos.mpr hA.card_pos) (mul_pos hm₁ hm₂)
  have hhat_pos : (0 : ℝ) < (B₂hat.card : ℝ) := Nat.cast_pos.mpr hhat_ne.card_pos
  have hhat_le : (B₂hat.card : ℝ) ≤ m₂ := Nat.cast_le.mpr (card_le_card hhat_sub)
  set C : G → Finset G := fun y => B₁.filter fun x => (x, y) ∈ A
  set Ahat : Finset (G × G) := A.filter fun q => q.1 ∈ B₁ ∧ q.2 ∈ B₂hat
  have hAhat_sub : Ahat ⊆ B₁ ×ˢ B₂hat := fun q hq => mem_product.mpr (mem_filter.mp hq).2
  set αhat : ℝ := (Ahat.card : ℝ) / (m₁ * (B₂hat.card : ℝ))
  have hαhat_pos : 0 < αhat := lt_trans (mul_pos (by norm_num) hα_pos) hαhat_gt_1516
  let chat : G → ℝ := fun y => ((C y).card : ℝ) / m₁ - αhat
  have hP2 : ∀ y ∈ B₂hat, -chat y < (9 / 1024 : ℝ) * α ^ 2 := by
    intro y hy
    obtain ⟨_, hge_raw, _⟩ := hP1 y hy
    have hge : (α - (2 : ℝ) ^ (-7 : ℤ) * α ^ 2) * m₁ ≤ ((C y).card : ℝ) := hge_raw
    have hdiv : α - (2 : ℝ) ^ (-7 : ℤ) * α ^ 2 ≤ ((C y).card : ℝ) / m₁ :=
      (le_div_iff₀ hm₁).mpr hge
    have hnum : (2 : ℝ) ^ (-7 : ℤ) + (2 : ℝ) ^ (-11 : ℤ) < (9 / 1024 : ℝ) := by norm_num
    have hmul := mul_lt_mul_of_pos_right hnum (sq_pos_of_pos hα_pos)
    calc -chat y = αhat - ((C y).card : ℝ) / m₁ := by dsimp only [chat]; ring
      _ < (α + (2 : ℝ) ^ (-11 : ℤ) * α ^ 2) - (α - (2 : ℝ) ^ (-7 : ℤ) * α ^ 2) := by
          simpa only [sub_eq_add_neg] using add_lt_add_of_lt_of_le hαhat_lt (neg_le_neg hdiv)
      _ = ((2 : ℝ) ^ (-7 : ℤ) + (2 : ℝ) ^ (-11 : ℤ)) * α ^ 2 := by ring
      _ < (9 / 1024 : ℝ) * α ^ 2 := hmul
  let ghat : G → G → ℝ := fun x y =>
    (if (x, y) ∈ Ahat then (1 : ℝ) else 0) -
      αhat * (if x ∈ B₁ then (1 : ℝ) else 0) * (if y ∈ B₂hat then (1 : ℝ) else 0)
  let Jhat : G → G → ℝ := fun y y' =>
    ∑ t : G, (if (t - y, y) ∈ Ahat then (1 : ℝ) else 0) *
      (if (t - y', y') ∈ Ahat then (1 : ℝ) else 0)
  let Sg : G → G → ℝ := fun y y' => ∑ x ∈ B₁, ghat x y * ghat x y'
  have hJhat_nn : ∀ y y', 0 ≤ Jhat y y' := fun y y' =>
    sum_nonneg fun _ _ => by split_ifs <;> norm_num
  set Ehat : ℝ := ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, Jhat y y'
  have hsum_Jhat : ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, Jhat y y' = Ehat := rfl
  have hm1_eq : m₁ = β₁ * N := by dsimp only [β₁]; exact (div_mul_cancel₀ m₁ hN_pos.ne').symm
  have hm2_eq : m₂ = β₂ * N := by dsimp only [β₂]; exact (div_mul_cancel₀ m₂ hN_pos.ne').symm
  clear_value N β₁ β₂ α αhat
  have hEhat_pos : 0 < Ehat :=
    lt_trans (by positivity : (0 : ℝ) < (225 / 1024 : ℝ) * α ^ 2 * β₁ ^ 2 * β₂ ^ 2 * N ^ 3)
      hEhat_gt_225
  -- Sub-step 3: Exact expansion onto rectangles `C y' × B₂hat`
  let Δ : G → G → ℝ := fun y' y =>
    (((C y').filter fun x => (x, y) ∈ A).card : ℝ) / ((C y').card : ℝ) - αhat
  have hΔ_le : ∀ y' ∈ B₂hat, ∀ y ∈ B₂hat, Δ y' y ≤ 1 := by
    intro y' hy' y _
    have hCy'_pos : (0 : ℝ) < ((C y').card : ℝ) := lt_trans (by positivity) (hP1 y' hy').1
    dsimp only [Δ]
    have hle : (((C y').filter fun x => (x, y) ∈ A).card : ℝ) / ((C y').card : ℝ) ≤ 1 :=
      (div_le_one hCy'_pos).mpr (Nat.cast_le.mpr (card_filter_le _ _))
    linarith
  have hSg_eq : ∀ y ∈ B₂hat, ∀ y' ∈ B₂hat,
      Sg y y' = ((C y').card : ℝ) * Δ y' y - αhat * m₁ * chat y := by
    intro y hy y' hy'
    have hCy'_pos : (0 : ℝ) < ((C y').card : ℝ) := lt_trans (by positivity) (hP1 y' hy').1
    have hpt : ∀ x ∈ B₁, ghat x y * ghat x y' =
        ((if x ∈ C y' then (1 : ℝ) else 0) * ((if (x, y) ∈ A then (1 : ℝ) else 0) - αhat)) -
        αhat * ((if (x, y) ∈ A then (1 : ℝ) else 0) - αhat) := by
      intro x hx
      dsimp only [ghat]
      have hmem1 : (x, y) ∈ Ahat ↔ (x, y) ∈ A := by
        simp only [Ahat, mem_filter, hx, hy, and_self, and_true]
      have hmem2 : (x, y') ∈ Ahat ↔ x ∈ C y' := by
        simp only [Ahat, C, mem_filter, hx, hy', and_self, and_true, true_and]
      rw [ite_eq_left hx, ite_eq_left hy, ite_eq_left hy', mul_one, mul_one,
        if_congr hmem1 rfl rfl, if_congr hmem2 rfl rfl]
      ring
    dsimp only [Sg]
    rw [sum_congr rfl hpt, sum_sub_distrib, ← mul_sum]
    have hpart1 : ∑ x ∈ B₁, (if x ∈ C y' then (1 : ℝ) else 0) *
        ((if (x, y) ∈ A then (1 : ℝ) else 0) - αhat) = ((C y').card : ℝ) * Δ y' y := by
      have hsub_C : C y' ⊆ B₁ := filter_subset _ _
      have h1 : ∑ x ∈ B₁, (if x ∈ C y' then (1 : ℝ) else 0) *
          ((if (x, y) ∈ A then (1 : ℝ) else 0) - αhat) =
          ∑ x ∈ C y', ((if (x, y) ∈ A then (1 : ℝ) else 0) - αhat) := by
        rw [← sum_subset hsub_C]
        · exact sum_congr rfl fun x hx => by rw [ite_eq_left hx, one_mul]
        · intro x _ hx; rw [ite_eq_right hx, zero_mul]
      rw [h1, sum_sub_distrib, sum_const, nsmul_eq_mul]
      have hcard_f : ∑ x ∈ C y', (if (x, y) ∈ A then (1 : ℝ) else 0) =
          (((C y').filter fun x => (x, y) ∈ A).card : ℝ) := by
        rw [sum_boole]
      rw [hcard_f]
      dsimp only [Δ]
      rw [mul_sub, mul_div_cancel₀ _ hCy'_pos.ne']
    have hpart2 : ∑ x ∈ B₁, ((if (x, y) ∈ A then (1 : ℝ) else 0) - αhat) = m₁ * chat y := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
      have hcard_c : ∑ x ∈ B₁, (if (x, y) ∈ A then (1 : ℝ) else 0) = ((C y).card : ℝ) := by
        dsimp only [C]; rw [sum_boole]
      rw [hcard_c]
      dsimp only [chat]
      rw [mul_sub, mul_div_cancel₀ _ hm₁.ne']
    rw [hpart1, hpart2]
    ring
  have hM1_gt : (2 : ℝ) ^ (-7 : ℤ) * α ^ 3 * β₁ * N * Ehat <
      ∑ y' ∈ B₂hat, ((C y').card : ℝ) * ∑ y ∈ B₂hat, Jhat y y' * Δ y' y := by
    have hsplit_JS : ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, Jhat y y' * Sg y y' =
        (∑ y' ∈ B₂hat, ((C y').card : ℝ) * ∑ y ∈ B₂hat, Jhat y y' * Δ y' y) +
        αhat * m₁ * ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, Jhat y y' * (-chat y) := by
      calc ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, Jhat y y' * Sg y y'
          = ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat,
              (((C y').card : ℝ) * (Jhat y y' * Δ y' y) +
                αhat * m₁ * (Jhat y y' * (-chat y))) :=
            sum_congr rfl fun y hy => sum_congr rfl fun y' hy' => by
              rw [hSg_eq y hy y' hy']; ring
        _ = (∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, ((C y').card : ℝ) * (Jhat y y' * Δ y' y)) +
            αhat * m₁ * ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, Jhat y y' * (-chat y) := by
            simp_rw [sum_add_distrib, ← mul_sum]
        _ = _ := by
            congr 1
            rw [sum_comm]
            exact sum_congr rfl fun y' _ => (mul_sum _ _ _).symm
    have hneg_c_le : αhat * m₁ * ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, Jhat y y' * (-chat y) ≤
        (9 / 1024 : ℝ) * α ^ 2 * αhat * β₁ * N * Ehat := by
      have h1 : ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, Jhat y y' * (-chat y) ≤
          (9 / 1024 : ℝ) * α ^ 2 * Ehat := by
        calc ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, Jhat y y' * (-chat y)
            ≤ ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, Jhat y y' * ((9 / 1024 : ℝ) * α ^ 2) :=
              sum_le_sum fun y hy => sum_le_sum fun y' _ =>
                mul_le_mul_of_nonneg_left (hP2 y hy).le (hJhat_nn y y')
          _ = (9 / 1024 : ℝ) * α ^ 2 * Ehat := by
              simp_rw [← sum_mul, hsum_Jhat]; ring
      rw [hm1_eq]
      have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ αhat * (β₁ * N) by positivity)
      linarith
    have hhalf_rhs : (225 / 16384 : ℝ) * α ^ 2 * αhat * β₁ * N * Ehat <
        αhat * Ehat ^ 2 / (16 * β₁ * β₂ ^ 2 * N ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]
      have hmul := mul_lt_mul_of_pos_left hEhat_gt_225 (show 0 < αhat * Ehat by positivity)
      have heq1 : (225 / 16384 : ℝ) * α ^ 2 * αhat * β₁ * N * Ehat *
          (16 * β₁ * β₂ ^ 2 * N ^ 2) =
          αhat * Ehat * ((225 / 1024 : ℝ) * α ^ 2 * β₁ ^ 2 * β₂ ^ 2 * N ^ 3) := by ring
      have heq2 : αhat * Ehat * Ehat = αhat * Ehat ^ 2 := by ring
      rw [heq1, ← heq2]
      exact hmul
    have h9_lt : (9 / 1024 : ℝ) < (225 / 16384 : ℝ) := by norm_num
    have hpos_f : 0 < α ^ 2 * αhat * β₁ * N * Ehat := by positivity
    have hM1_ge_half : αhat * Ehat ^ 2 / (16 * β₁ * β₂ ^ 2 * N ^ 2) <
        ∑ y' ∈ B₂hat, ((C y').card : ℝ) * ∑ y ∈ B₂hat, Jhat y y' * Δ y' y := by
      have hsplit_half : αhat * Ehat ^ 2 / (8 * β₁ * β₂ ^ 2 * N ^ 2) =
          αhat * Ehat ^ 2 / (16 * β₁ * β₂ ^ 2 * N ^ 2) +
          αhat * Ehat ^ 2 / (16 * β₁ * β₂ ^ 2 * N ^ 2) := by ring
      have hneg_lt_half : αhat * m₁ * ∑ y ∈ B₂hat, ∑ y' ∈ B₂hat, Jhat y y' * (-chat y) <
          αhat * Ehat ^ 2 / (16 * β₁ * β₂ ^ 2 * N ^ 2) := by
        have h1 := mul_lt_mul_of_pos_right h9_lt hpos_f
        have heq1 : (9 / 1024 : ℝ) * (α ^ 2 * αhat * β₁ * N * Ehat) =
            (9 / 1024 : ℝ) * α ^ 2 * αhat * β₁ * N * Ehat := by ring
        have heq2 : (225 / 16384 : ℝ) * (α ^ 2 * αhat * β₁ * N * Ehat) =
            (225 / 16384 : ℝ) * α ^ 2 * αhat * β₁ * N * Ehat := by ring
        rw [heq1, heq2] at h1
        exact hneg_c_le.trans_lt (h1.trans hhalf_rhs)
      linarith only [hJS_ge, hsplit_JS, hsplit_half, hneg_lt_half]
    have hnum_gt : (2 : ℝ) ^ (-7 : ℤ) < (15 / 16 : ℝ) * (225 / 16384 : ℝ) := by norm_num
    have hpos_e : 0 < α ^ 3 * β₁ * N * Ehat := by positivity
    have h3375 : (2 : ℝ) ^ (-7 : ℤ) * α ^ 3 * β₁ * N * Ehat <
        (225 / 16384 : ℝ) * α ^ 2 * αhat * β₁ * N * Ehat := by
      have h1 : (15 / 16 : ℝ) * (225 / 16384 : ℝ) * α ^ 3 * β₁ * N * Ehat <
          (225 / 16384 : ℝ) * α ^ 2 * αhat * β₁ * N * Ehat := by
        have hpos : 0 < (225 / 16384 : ℝ) * α ^ 2 * β₁ * N * Ehat := by positivity
        have hmul := mul_lt_mul_of_pos_right hαhat_gt_1516 hpos
        have heq1 : (15 / 16 : ℝ) * α * ((225 / 16384 : ℝ) * α ^ 2 * β₁ * N * Ehat) =
            (15 / 16 : ℝ) * (225 / 16384 : ℝ) * α ^ 3 * β₁ * N * Ehat := by ring
        have heq2 : αhat * ((225 / 16384 : ℝ) * α ^ 2 * β₁ * N * Ehat) =
            (225 / 16384 : ℝ) * α ^ 2 * αhat * β₁ * N * Ehat := by ring
        rwa [heq1, heq2] at hmul
      have h2 := mul_lt_mul_of_pos_right hnum_gt hpos_e
      have heq1 : (2 : ℝ) ^ (-7 : ℤ) * (α ^ 3 * β₁ * N * Ehat) =
          (2 : ℝ) ^ (-7 : ℤ) * α ^ 3 * β₁ * N * Ehat := by ring
      have heq2 : (15 / 16 : ℝ) * (225 / 16384 : ℝ) * (α ^ 3 * β₁ * N * Ehat) =
          (15 / 16 : ℝ) * (225 / 16384 : ℝ) * α ^ 3 * β₁ * N * Ehat := by ring
      rw [heq1, heq2] at h2
      exact h2.trans h1
    exact h3375.trans (hhalf_rhs.trans hM1_ge_half)
  let what : G → ℝ := fun y' => ∑ y ∈ B₂hat, Jhat y y'
  have hwhat_nn : ∀ y', 0 ≤ what y' := fun y' => sum_nonneg fun y _ => hJhat_nn y y'
  have hsum_what : ∑ y' ∈ B₂hat, what y' = Ehat := by
    dsimp only [what]; rw [sum_comm]
  clear_value Ehat
  have hex_y' : ∃ y' ∈ B₂hat,
      (2 : ℝ) ^ (-10 : ℤ) * α ^ 2 * Ehat / (B₂hat.card : ℝ) ≤ what y' ∧
      (2 : ℝ) ^ (-9 : ℤ) * α ^ 2 * what y' < ∑ y ∈ B₂hat, Jhat y y' * Δ y' y := by
    by_contra hnone
    push Not at hnone
    have hCy_ub : ∀ y' ∈ B₂hat, ((C y').card : ℝ) < 2 * α * β₁ * N := fun y' hy' => by
      obtain ⟨_, _, hCy⟩ := hP1 y' hy'
      calc ((C y').card : ℝ) < 2 * α * m₁ := hCy
        _ = 2 * α * (β₁ * N) := by rw [hm1_eq]
        _ = 2 * α * β₁ * N := by ring
    have hCw_le : ∑ y' ∈ B₂hat, ((C y').card : ℝ) * ((2 : ℝ) ^ (-9 : ℤ) * α ^ 2 * what y') ≤
        (2 : ℝ) ^ (-8 : ℤ) * α ^ 3 * β₁ * N * Ehat := by
      calc ∑ y' ∈ B₂hat, ((C y').card : ℝ) * ((2 : ℝ) ^ (-9 : ℤ) * α ^ 2 * what y')
          ≤ ∑ y' ∈ B₂hat, (2 * α * β₁ * N) * ((2 : ℝ) ^ (-9 : ℤ) * α ^ 2 * what y') :=
            sum_le_sum fun y' hy' =>
              mul_le_mul_of_nonneg_right (hCy_ub y' hy').le
                (mul_nonneg (by positivity) (hwhat_nn y'))
        _ = (2 : ℝ) ^ (-8 : ℤ) * α ^ 3 * β₁ * N * Ehat := by
            have hconst : (2 : ℝ) * (2 : ℝ) ^ (-9 : ℤ) = (2 : ℝ) ^ (-8 : ℤ) := by norm_num
            calc ∑ y' ∈ B₂hat, (2 * α * β₁ * N) * ((2 : ℝ) ^ (-9 : ℤ) * α ^ 2 * what y')
                = ((2 : ℝ) * (2 : ℝ) ^ (-9 : ℤ) * α ^ 3 * β₁ * N) *
                    ∑ y' ∈ B₂hat, what y' := by
                  rw [mul_sum]
                  exact sum_congr rfl fun y' _ => by ring
              _ = _ := by rw [hconst, hsum_what]
    have hdiff_gt : (2 : ℝ) ^ (-8 : ℤ) * α ^ 3 * β₁ * N * Ehat <
        ∑ y' ∈ B₂hat, ((C y').card : ℝ) *
          ((∑ y ∈ B₂hat, Jhat y y' * Δ y' y) - (2 : ℝ) ^ (-9 : ℤ) * α ^ 2 * what y') := by
      have hsplit : ∑ y' ∈ B₂hat, ((C y').card : ℝ) *
            ((∑ y ∈ B₂hat, Jhat y y' * Δ y' y) - (2 : ℝ) ^ (-9 : ℤ) * α ^ 2 * what y') =
          (∑ y' ∈ B₂hat, ((C y').card : ℝ) * ∑ y ∈ B₂hat, Jhat y y' * Δ y' y) -
          (∑ y' ∈ B₂hat, ((C y').card : ℝ) * ((2 : ℝ) ^ (-9 : ℤ) * α ^ 2 * what y')) := by
        simp_rw [mul_sub, sum_sub_distrib]
      have hnum : (2 : ℝ) ^ (-7 : ℤ) - (2 : ℝ) ^ (-8 : ℤ) = (2 : ℝ) ^ (-8 : ℤ) := by norm_num
      have heq : (2 : ℝ) ^ (-7 : ℤ) * α ^ 3 * β₁ * N * Ehat -
          (2 : ℝ) ^ (-8 : ℤ) * α ^ 3 * β₁ * N * Ehat =
          (2 : ℝ) ^ (-8 : ℤ) * α ^ 3 * β₁ * N * Ehat := by
        calc _ = ((2 : ℝ) ^ (-7 : ℤ) - (2 : ℝ) ^ (-8 : ℤ)) * α ^ 3 * β₁ * N * Ehat := by ring
          _ = _ := by rw [hnum]
      rw [hsplit, ← heq]
      exact (sub_lt_sub_right hM1_gt _).trans_le (sub_le_sub_left hCw_le _)
    have hdiff_le : ∑ y' ∈ B₂hat, ((C y').card : ℝ) *
          ((∑ y ∈ B₂hat, Jhat y y' * Δ y' y) - (2 : ℝ) ^ (-9 : ℤ) * α ^ 2 * what y') ≤
        (2 : ℝ) ^ (-9 : ℤ) * α ^ 3 * β₁ * N * Ehat := by
      calc ∑ y' ∈ B₂hat, ((C y').card : ℝ) *
            ((∑ y ∈ B₂hat, Jhat y y' * Δ y' y) - (2 : ℝ) ^ (-9 : ℤ) * α ^ 2 * what y')
          ≤ ∑ _y' ∈ B₂hat, (2 * α * β₁ * N) *
              ((2 : ℝ) ^ (-10 : ℤ) * α ^ 2 * Ehat / (B₂hat.card : ℝ)) := by
            refine sum_le_sum fun y' hy' => ?_
            by_cases hw : (2 : ℝ) ^ (-10 : ℤ) * α ^ 2 * Ehat / (B₂hat.card : ℝ) ≤ what y'
            · have hle0 : (∑ y ∈ B₂hat, Jhat y y' * Δ y' y) -
                  (2 : ℝ) ^ (-9 : ℤ) * α ^ 2 * what y' ≤ 0 :=
                sub_nonpos.mpr (hnone y' hy' hw)
              have h1 : ((C y').card : ℝ) * ((∑ y ∈ B₂hat, Jhat y y' * Δ y' y) -
                  (2 : ℝ) ^ (-9 : ℤ) * α ^ 2 * what y') ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hle0
              exact h1.trans (mul_nonneg (by positivity)
                (div_nonneg (by positivity) hhat_pos.le))
            · push Not at hw
              have hΔsum : ∑ y ∈ B₂hat, Jhat y y' * Δ y' y ≤ what y' :=
                sum_le_sum fun y hy =>
                  mul_le_of_le_one_right (hJhat_nn y y') (hΔ_le y' hy' y hy)
              have hsub_le : (∑ y ∈ B₂hat, Jhat y y' * Δ y' y) -
                  (2 : ℝ) ^ (-9 : ℤ) * α ^ 2 * what y' ≤
                  (2 : ℝ) ^ (-10 : ℤ) * α ^ 2 * Ehat / (B₂hat.card : ℝ) := by
                have hnn : 0 ≤ (2 : ℝ) ^ (-9 : ℤ) * α ^ 2 * what y' :=
                  mul_nonneg (by positivity) (hwhat_nn y')
                exact (sub_le_self _ hnn).trans (hΔsum.trans hw.le)
              have h1 : ((C y').card : ℝ) * ((∑ y ∈ B₂hat, Jhat y y' * Δ y' y) -
                  (2 : ℝ) ^ (-9 : ℤ) * α ^ 2 * what y') ≤
                  ((C y').card : ℝ) * ((2 : ℝ) ^ (-10 : ℤ) * α ^ 2 * Ehat / (B₂hat.card : ℝ)) :=
                mul_le_mul_of_nonneg_left hsub_le (Nat.cast_nonneg _)
              exact h1.trans (mul_le_mul_of_nonneg_right (hCy_ub y' hy').le
                (div_nonneg (by positivity) hhat_pos.le))
        _ = (2 : ℝ) ^ (-9 : ℤ) * α ^ 3 * β₁ * N * Ehat := by
            rw [sum_const, nsmul_eq_mul]
            have hconst : (2 : ℝ) * (2 : ℝ) ^ (-10 : ℤ) = (2 : ℝ) ^ (-9 : ℤ) := by norm_num
            have hcancel : (B₂hat.card : ℝ) *
                ((2 * α * β₁ * N) * ((2 : ℝ) ^ (-10 : ℤ) * α ^ 2 * Ehat / (B₂hat.card : ℝ))) =
                ((2 : ℝ) * (2 : ℝ) ^ (-10 : ℤ)) * α ^ 3 * β₁ * N * Ehat := by
              rw [mul_left_comm, mul_div_cancel₀ _ hhat_pos.ne']
              ring
            rw [hcancel, hconst]
    have hnum : (2 : ℝ) ^ (-9 : ℤ) < (2 : ℝ) ^ (-8 : ℤ) := by norm_num
    have hpos : 0 < α ^ 3 * β₁ * N * Ehat := by positivity
    have hlt := mul_lt_mul_of_pos_right hnum hpos
    have heq1 : (2 : ℝ) ^ (-9 : ℤ) * (α ^ 3 * β₁ * N * Ehat) =
        (2 : ℝ) ^ (-9 : ℤ) * α ^ 3 * β₁ * N * Ehat := by ring
    have heq2 : (2 : ℝ) ^ (-8 : ℤ) * (α ^ 3 * β₁ * N * Ehat) =
        (2 : ℝ) ^ (-8 : ℤ) * α ^ 3 * β₁ * N * Ehat := by ring
    rw [heq1, heq2] at hlt
    exact not_lt.mpr (hdiff_le.trans hlt.le) hdiff_gt
  obtain ⟨y's, hy's, hw_ge, hΔ_gt⟩ := hex_y'
  -- Sub-step 4: Level-set extraction of `B₂'` + single `B₁`-Parseval cap
  set B₁' : Finset G := C y's
  set B₂' : Finset G := B₂hat.filter fun y => (2 : ℝ) ^ (-10 : ℤ) * α ^ 2 < Δ y's y
  have hB₁'_sub : B₁' ⊆ B₁ := filter_subset _ _
  have hB₂'_sub : B₂' ⊆ B₂ := (filter_subset _ _).trans hhat_sub
  have hB₁'_ratio : (1 / 2 : ℝ) * α ≤ (B₁'.card : ℝ) / m₁ :=
    (le_div_iff₀ hm₁).mpr (hP1 y's hy's).1.le
  have hB₁'_ne : B₁'.Nonempty :=
    card_pos.mp (Nat.cast_pos.mp
      (lt_trans (mul_pos (mul_pos (by norm_num) hα_pos) hm₁) (hP1 y's hy's).1))
  have hB₁'_pos : (0 : ℝ) < (B₁'.card : ℝ) := Nat.cast_pos.mpr hB₁'_ne.card_pos
  have hw_gt_13 : (2 : ℝ) ^ (-13 : ℤ) * α ^ 4 * β₁ ^ 2 * β₂ * N ^ 2 < what y's := by
    have h1 : (2 : ℝ) ^ (-10 : ℤ) * α ^ 2 *
        ((225 / 1024 : ℝ) * α ^ 2 * β₁ ^ 2 * β₂ ^ 2 * N ^ 3) / (β₂ * N) <
        (2 : ℝ) ^ (-10 : ℤ) * α ^ 2 * Ehat / (B₂hat.card : ℝ) := by
      have hhat_le_b : (B₂hat.card : ℝ) ≤ β₂ * N := by rwa [← hm2_eq]
      have hnum_lt : (2 : ℝ) ^ (-10 : ℤ) * α ^ 2 *
          ((225 / 1024 : ℝ) * α ^ 2 * β₁ ^ 2 * β₂ ^ 2 * N ^ 3) <
          (2 : ℝ) ^ (-10 : ℤ) * α ^ 2 * Ehat :=
        mul_lt_mul_of_pos_left hEhat_gt_225 (by positivity)
      calc _ < (2 : ℝ) ^ (-10 : ℤ) * α ^ 2 * Ehat / (β₂ * N) :=
            div_lt_div_of_pos_right hnum_lt (by positivity)
        _ ≤ (2 : ℝ) ^ (-10 : ℤ) * α ^ 2 * Ehat / (B₂hat.card : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hhat_pos hhat_le_b
    have hsimp : (2 : ℝ) ^ (-10 : ℤ) * α ^ 2 *
        ((225 / 1024 : ℝ) * α ^ 2 * β₁ ^ 2 * β₂ ^ 2 * N ^ 3) / (β₂ * N) =
        (225 / 1048576 : ℝ) * α ^ 4 * β₁ ^ 2 * β₂ * N ^ 2 := by
      field_simp [hβ₂_pos.ne', hN_pos.ne']; norm_num
    have h225 : (2 : ℝ) ^ (-13 : ℤ) < (225 / 1048576 : ℝ) := by norm_num
    have hpos : 0 < α ^ 4 * β₁ ^ 2 * β₂ * N ^ 2 := by positivity
    have h2 := mul_lt_mul_of_pos_right h225 hpos
    have heq1 : (2 : ℝ) ^ (-13 : ℤ) * (α ^ 4 * β₁ ^ 2 * β₂ * N ^ 2) =
        (2 : ℝ) ^ (-13 : ℤ) * α ^ 4 * β₁ ^ 2 * β₂ * N ^ 2 := by ring
    have heq2 : (225 / 1048576 : ℝ) * (α ^ 4 * β₁ ^ 2 * β₂ * N ^ 2) =
        (225 / 1048576 : ℝ) * α ^ 4 * β₁ ^ 2 * β₂ * N ^ 2 := by ring
    rw [heq1, heq2] at h2
    exact (h2.trans (hsimp ▸ h1)).trans_le hw_ge
  have hJ_sum_gt : (2 : ℝ) ^ (-23 : ℤ) * α ^ 6 * β₁ ^ 2 * β₂ * N ^ 2 <
      ∑ y ∈ B₂', Jhat y y's := by
    have hsplit : ∑ y ∈ B₂hat, Jhat y y's * Δ y's y ≤
        (∑ y ∈ B₂', Jhat y y's) + (2 : ℝ) ^ (-10 : ℤ) * α ^ 2 * what y's := by
      rw [← sum_sdiff (filter_subset _ _ : B₂' ⊆ B₂hat), add_comm]
      refine add_le_add ?_ ?_
      · exact sum_le_sum fun y hy =>
          mul_le_of_le_one_right (hJhat_nn y y's) (hΔ_le y's hy's y (mem_filter.mp hy).1)
      · calc ∑ y ∈ B₂hat \ B₂', Jhat y y's * Δ y's y
            ≤ ∑ y ∈ B₂hat \ B₂', Jhat y y's * ((2 : ℝ) ^ (-10 : ℤ) * α ^ 2) :=
              sum_le_sum fun y hy => by
                have hle : Δ y's y ≤ (2 : ℝ) ^ (-10 : ℤ) * α ^ 2 :=
                  not_lt.mp fun hlt =>
                    (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1, hlt⟩)
                exact mul_le_mul_of_nonneg_left hle (hJhat_nn y y's)
          _ ≤ ∑ y ∈ B₂hat, Jhat y y's * ((2 : ℝ) ^ (-10 : ℤ) * α ^ 2) :=
              sum_le_sum_of_subset_of_nonneg sdiff_subset fun y _ _ =>
                mul_nonneg (hJhat_nn y y's) (by positivity)
          _ = (2 : ℝ) ^ (-10 : ℤ) * α ^ 2 * what y's := by
              rw [← sum_mul]; dsimp only [what]; ring
    have hnum1 : (2 : ℝ) ^ (-9 : ℤ) - (2 : ℝ) ^ (-10 : ℤ) = (2 : ℝ) ^ (-10 : ℤ) := by norm_num
    have hnum2 : (2 : ℝ) ^ (-10 : ℤ) * (2 : ℝ) ^ (-13 : ℤ) = (2 : ℝ) ^ (-23 : ℤ) := by norm_num
    have h1 : (2 : ℝ) ^ (-10 : ℤ) * α ^ 2 * what y's < ∑ y ∈ B₂', Jhat y y's := by
      have hlt := hΔ_gt.trans_le hsplit
      have hsub := sub_lt_iff_lt_add.mpr hlt
      have heq : (2 : ℝ) ^ (-9 : ℤ) * α ^ 2 * what y's -
          (2 : ℝ) ^ (-10 : ℤ) * α ^ 2 * what y's = (2 : ℝ) ^ (-10 : ℤ) * α ^ 2 * what y's := by
        calc _ = ((2 : ℝ) ^ (-9 : ℤ) - (2 : ℝ) ^ (-10 : ℤ)) * α ^ 2 * what y's := by ring
          _ = _ := by rw [hnum1]
      rwa [heq] at hsub
    have h2 := mul_lt_mul_of_pos_left hw_gt_13
      (show 0 < (2 : ℝ) ^ (-10 : ℤ) * α ^ 2 by positivity)
    have heq : (2 : ℝ) ^ (-10 : ℤ) * α ^ 2 * ((2 : ℝ) ^ (-13 : ℤ) * α ^ 4 * β₁ ^ 2 * β₂ * N ^ 2) =
        (2 : ℝ) ^ (-23 : ℤ) * α ^ 6 * β₁ ^ 2 * β₂ * N ^ 2 := by
      calc _ = ((2 : ℝ) ^ (-10 : ℤ) * (2 : ℝ) ^ (-13 : ℤ)) * α ^ 6 * β₁ ^ 2 * β₂ * N ^ 2 := by ring
        _ = _ := by rw [hnum2]
    rw [heq] at h2
    exact h2.trans h1
  have hJ_sum_le : ∑ y ∈ B₂', Jhat y y's ≤
      2 * α * β₁ ^ 2 * N * (B₂'.card : ℝ) +
        (2 : ℝ) ^ (-24 : ℤ) * α ^ 6 * β₁ ^ 2 * β₂ * N ^ 2 := by
    let φ : G → ℝ := fun t => if t - y's ∈ B₁' then (1 : ℝ) else 0
    let ψ : G → ℝ := fun y => if y ∈ B₂' then (1 : ℝ) else 0
    let bB₁ : G → ℝ := fun z => (if z ∈ B₁ then (1 : ℝ) else 0) - β₁
    have hJ_le_double : ∑ y ∈ B₂', Jhat y y's ≤
        ∑ t : G, ∑ y : G, φ t * ψ y * (if t - y ∈ B₁ then (1 : ℝ) else 0) := by
      calc ∑ y ∈ B₂', Jhat y y's
          = ∑ y ∈ B₂', ∑ t : G, (if (t - y, y) ∈ Ahat then (1 : ℝ) else 0) *
              (if (t - y's, y's) ∈ Ahat then (1 : ℝ) else 0) := rfl
        _ = ∑ t : G, ∑ y ∈ B₂', (if (t - y, y) ∈ Ahat then (1 : ℝ) else 0) *
              (if (t - y's, y's) ∈ Ahat then (1 : ℝ) else 0) := sum_comm
        _ ≤ ∑ t : G, ∑ y ∈ B₂', φ t * ψ y * (if t - y ∈ B₁ then (1 : ℝ) else 0) := by
            refine sum_le_sum fun t _ => sum_le_sum fun y hy => ?_
            dsimp only [φ, ψ]
            rw [ite_eq_left hy, mul_one]
            by_cases h1 : (t - y, y) ∈ Ahat
            · have htyB₁ : t - y ∈ B₁ := (mem_product.mp (hAhat_sub h1)).1
              rw [ite_eq_left h1, one_mul, ite_eq_left htyB₁, mul_one]
              by_cases h2 : (t - y's, y's) ∈ Ahat
              · have hmemB₁' : t - y's ∈ B₁' :=
                  mem_filter.mpr ⟨(mem_product.mp (hAhat_sub h2)).1, (mem_filter.mp h2).1⟩
                rw [ite_eq_left h2, ite_eq_left hmemB₁']
              · rw [ite_eq_right h2]; split_ifs <;> norm_num
            · rw [ite_eq_right h1, zero_mul]
              have : (0 : ℝ) ≤ if t - y's ∈ B₁' then 1 else 0 := by split_ifs <;> norm_num
              have : (0 : ℝ) ≤ if t - y ∈ B₁ then 1 else 0 := by split_ifs <;> norm_num
              positivity
        _ = ∑ t : G, ∑ y : G, φ t * ψ y * (if t - y ∈ B₁ then (1 : ℝ) else 0) := by
            refine sum_congr rfl fun t _ => ?_
            exact sum_subset (subset_univ B₂') fun y _ hy => by
              dsimp only [ψ]; rw [ite_eq_right hy, mul_zero, zero_mul]
    have hsum_φ : ∑ t : G, φ t = (B₁'.card : ℝ) := by
      have hshift := Fintype.sum_equiv (Equiv.subRight y's) φ
        (fun u => if u ∈ B₁' then (1 : ℝ) else 0) fun _ => rfl
      rw [hshift, sum_boole, filter_mem_eq_inter, univ_inter]
    have hsum_ψ : ∑ y : G, ψ y = (B₂'.card : ℝ) := by
      dsimp only [ψ]
      rw [sum_boole, filter_mem_eq_inter, univ_inter]
    have hsum_φ2 : ∑ t : G, φ t ^ 2 = (B₁'.card : ℝ) := by
      rw [← hsum_φ]
      exact sum_congr rfl fun t _ => by dsimp only [φ]; split_ifs <;> norm_num
    have hsum_ψ2 : ∑ y : G, ψ y ^ 2 = (B₂'.card : ℝ) := by
      rw [← hsum_ψ]
      exact sum_congr rfl fun y _ => by dsimp only [ψ]; split_ifs <;> norm_num
    have hsplit_B₁ : ∑ t : G, ∑ y : G, φ t * ψ y * (if t - y ∈ B₁ then (1 : ℝ) else 0) =
        β₁ * (B₁'.card : ℝ) * (B₂'.card : ℝ) +
          ∑ t : G, ∑ y : G, φ t * ψ y * bB₁ (t - y) := by
      have hpt : ∀ t y, φ t * ψ y * (if t - y ∈ B₁ then (1 : ℝ) else 0) =
          β₁ * (φ t * ψ y) + φ t * ψ y * bB₁ (t - y) := fun t y => by
        dsimp only [bB₁]; ring
      simp_rw [hpt, sum_add_distrib, ← mul_sum]
      congr 1
      simp_rw [hsum_ψ, ← sum_mul, hsum_φ]
      ring
    have hbil := abs_sum_bilinear_sub_le p m hη_nn hu₁ φ ψ
    dsimp only at hbil
    rw [← hN_def, ← hβ₁_def, hsum_φ2, hsum_ψ2] at hbil
    have hterm1 : β₁ * (B₁'.card : ℝ) * (B₂'.card : ℝ) ≤
        2 * α * β₁ ^ 2 * N * (B₂'.card : ℝ) := by
      have hCy : (B₁'.card : ℝ) < 2 * α * β₁ * N := by
        obtain ⟨_, _, hCy_s⟩ := hP1 y's hy's
        calc (B₁'.card : ℝ) < 2 * α * m₁ := hCy_s
          _ = 2 * α * (β₁ * N) := by rw [hm1_eq]
          _ = 2 * α * β₁ * N := by ring
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCy.le hβ₁_pos.le)
        (Nat.cast_nonneg B₂'.card)
      have heq : β₁ * (2 * α * β₁ * N) * (B₂'.card : ℝ) = 2 * α * β₁ ^ 2 * N * (B₂'.card : ℝ) := by
        ring
      rwa [heq] at hmul
    have hterm2 : η * N * Real.sqrt (B₁'.card : ℝ) * Real.sqrt (B₂'.card : ℝ) ≤
        (2 : ℝ) ^ (-24 : ℤ) * α ^ 6 * β₁ ^ 2 * β₂ * N ^ 2 := by
      have hB1_le : (B₁'.card : ℝ) ≤ β₁ * N := by
        have h1 : (B₁'.card : ℝ) ≤ m₁ := Nat.cast_le.mpr (card_le_card hB₁'_sub)
        linarith
      have hB2_le : (B₂'.card : ℝ) ≤ β₂ * N := by
        have h1 : (B₂'.card : ℝ) ≤ m₂ := Nat.cast_le.mpr (card_le_card hB₂'_sub)
        linarith
      have hs1 : Real.sqrt (B₁'.card : ℝ) ≤ Real.sqrt β₁ * Real.sqrt N := by
        rw [← Real.sqrt_mul hβ₁_pos.le]; exact Real.sqrt_le_sqrt hB1_le
      have hs2 : Real.sqrt (B₂'.card : ℝ) ≤ Real.sqrt β₂ * Real.sqrt N := by
        rw [← Real.sqrt_mul hβ₂_pos.le]; exact Real.sqrt_le_sqrt hB2_le
      have hmul_s : Real.sqrt (B₁'.card : ℝ) * Real.sqrt (B₂'.card : ℝ) ≤
          Real.sqrt (β₁ * β₂) * N := by
        calc Real.sqrt (B₁'.card : ℝ) * Real.sqrt (B₂'.card : ℝ)
            ≤ (Real.sqrt β₁ * Real.sqrt N) * (Real.sqrt β₂ * Real.sqrt N) :=
              mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by positivity)
          _ = (Real.sqrt β₁ * Real.sqrt β₂) * (Real.sqrt N * Real.sqrt N) := by ring
          _ = Real.sqrt (β₁ * β₂) * N := by
              rw [← Real.sqrt_mul hβ₁_pos.le, Real.mul_self_sqrt hN_pos.le]
      have hη_b : η * Real.sqrt (β₁ * β₂) ≤
          (2 : ℝ) ^ (-24 : ℤ) * α ^ 6 * β₁ ^ 2 * β₂ := by
        have h1 := mul_le_mul_of_nonneg_right hH2 (Real.sqrt_nonneg (β₁ * β₂))
        have hsq : Real.sqrt (β₁ * β₂) * Real.sqrt (β₁ * β₂) = β₁ * β₂ :=
          Real.mul_self_sqrt (by positivity)
        have h2 : (2 : ℝ) ^ (-24 : ℤ) * α ^ 6 * (β₁ * β₂) * Real.sqrt (β₁ * β₂) *
            Real.sqrt (β₁ * β₂) = (2 : ℝ) ^ (-24 : ℤ) * α ^ 6 * β₁ ^ 2 * β₂ ^ 2 := by
          calc _ = (2 : ℝ) ^ (-24 : ℤ) * α ^ 6 * (β₁ * β₂) *
                (Real.sqrt (β₁ * β₂) * Real.sqrt (β₁ * β₂)) := by ring
            _ = _ := by rw [hsq]; ring
        have hβ₂_sq : β₂ ^ 2 ≤ β₂ := by
          rw [sq]; exact mul_le_of_le_one_right hβ₂_pos.le hβ₂_le
        have hpos : 0 ≤ (2 : ℝ) ^ (-24 : ℤ) * α ^ 6 * β₁ ^ 2 := by positivity
        have h3 := mul_le_mul_of_nonneg_left hβ₂_sq hpos
        exact (h1.trans_eq h2).trans h3
      calc η * N * Real.sqrt (B₁'.card : ℝ) * Real.sqrt (B₂'.card : ℝ)
          = η * N * (Real.sqrt (B₁'.card : ℝ) * Real.sqrt (B₂'.card : ℝ)) := by ring
        _ ≤ η * N * (Real.sqrt (β₁ * β₂) * N) :=
            mul_le_mul_of_nonneg_left hmul_s (by positivity)
        _ = (η * Real.sqrt (β₁ * β₂)) * N ^ 2 := by ring
        _ ≤ (2 : ℝ) ^ (-24 : ℤ) * α ^ 6 * β₁ ^ 2 * β₂ * N ^ 2 :=
            mul_le_mul_of_nonneg_right hη_b (sq_nonneg N)
    have habs := le_abs_self (∑ t : G, ∑ y : G, φ t * ψ y * bB₁ (t - y))
    exact hJ_le_double.trans
      (hsplit_B₁.le.trans (add_le_add hterm1 (habs.trans (hbil.trans hterm2))))
  have hB₂'_ratio : (2 : ℝ) ^ (-25 : ℤ) * α ^ 5 < (B₂'.card : ℝ) / m₂ := by
    have hnum : (2 : ℝ) ^ (-23 : ℤ) - (2 : ℝ) ^ (-24 : ℤ) = (2 : ℝ) ^ (-24 : ℤ) := by norm_num
    have hgt : (2 : ℝ) ^ (-24 : ℤ) * α ^ 6 * β₁ ^ 2 * β₂ * N ^ 2 <
        2 * α * β₁ ^ 2 * N * (B₂'.card : ℝ) := by
      have hlt := hJ_sum_gt.trans_le hJ_sum_le
      have hsub := sub_lt_iff_lt_add.mpr hlt
      have heq : (2 : ℝ) ^ (-23 : ℤ) * α ^ 6 * β₁ ^ 2 * β₂ * N ^ 2 -
          (2 : ℝ) ^ (-24 : ℤ) * α ^ 6 * β₁ ^ 2 * β₂ * N ^ 2 =
          (2 : ℝ) ^ (-24 : ℤ) * α ^ 6 * β₁ ^ 2 * β₂ * N ^ 2 := by
        calc _ = ((2 : ℝ) ^ (-23 : ℤ) - (2 : ℝ) ^ (-24 : ℤ)) * α ^ 6 * β₁ ^ 2 * β₂ * N ^ 2 := by
              ring
          _ = _ := by rw [hnum]
      rwa [heq] at hsub
    rw [lt_div_iff₀ hm₂, hm2_eq]
    have hnum2 : (2 : ℝ) ^ (-25 : ℤ) * 2 = (2 : ℝ) ^ (-24 : ℤ) := by norm_num
    have hpos : 0 < 2 * α * β₁ ^ 2 * N := by positivity
    have hmul : (2 : ℝ) ^ (-25 : ℤ) * α ^ 5 * (β₂ * N) * (2 * α * β₁ ^ 2 * N) =
        (2 : ℝ) ^ (-24 : ℤ) * α ^ 6 * β₁ ^ 2 * β₂ * N ^ 2 := by
      calc _ = ((2 : ℝ) ^ (-25 : ℤ) * 2) * α ^ 6 * β₁ ^ 2 * β₂ * N ^ 2 := by ring
        _ = _ := by rw [hnum2]
    exact lt_of_mul_lt_mul_right (by rw [hmul]; exact hgt.trans_eq (mul_comm _ _)) hpos.le
  have hB₂'_ne : B₂'.Nonempty := card_pos.mp (Nat.cast_pos.mp
    ((div_pos_iff_of_pos_right hm₂).mp (lt_trans (by positivity) hB₂'_ratio)))
  have hB₂'_pos : (0 : ℝ) < (B₂'.card : ℝ) := Nat.cast_pos.mpr hB₂'_ne.card_pos
  refine ⟨B₁', B₂', hB₁'_sub, hB₂'_sub, hB₁'_ne, hB₂'_ne, ?_, hB₁'_ratio, hB₂'_ratio.le⟩
  rw [card_filter_rect_eq_sum, sum_comm, le_div_iff₀ (mul_pos hB₁'_pos hB₂'_pos)]
  have hrow_ge : ∀ y ∈ B₂', (α + (2 : ℝ) ^ (-11 : ℤ) * α ^ 2) * (B₁'.card : ℝ) ≤
      ∑ x ∈ B₁', if (x, y) ∈ A then (1 : ℝ) else 0 := by
    intro y hy
    have hΔy : (2 : ℝ) ^ (-10 : ℤ) * α ^ 2 < Δ y's y := (mem_filter.mp hy).2
    have hnum : (2 : ℝ) ^ (-10 : ℤ) - (2 : ℝ) ^ (-11 : ℤ) = (2 : ℝ) ^ (-11 : ℤ) := by norm_num
    have hdens_y : α + (2 : ℝ) ^ (-11 : ℤ) * α ^ 2 <
        (((B₁'.filter fun x => (x, y) ∈ A).card : ℝ) / (B₁'.card : ℝ)) := by
      dsimp only [Δ] at hΔy
      have h1 : αhat + (2 : ℝ) ^ (-10 : ℤ) * α ^ 2 <
          (((B₁'.filter fun x => (x, y) ∈ A).card : ℝ) / (B₁'.card : ℝ)) :=
        lt_sub_iff_add_lt'.mp hΔy
      have h2 : α + (2 : ℝ) ^ (-11 : ℤ) * α ^ 2 =
          (α - (2 : ℝ) ^ (-11 : ℤ) * α ^ 2) + (2 : ℝ) ^ (-10 : ℤ) * α ^ 2 := by
        calc α + (2 : ℝ) ^ (-11 : ℤ) * α ^ 2
            = α + ((2 : ℝ) ^ (-10 : ℤ) - (2 : ℝ) ^ (-11 : ℤ)) * α ^ 2 := by rw [hnum]
          _ = (α - (2 : ℝ) ^ (-11 : ℤ) * α ^ 2) + (2 : ℝ) ^ (-10 : ℤ) * α ^ 2 := by ring
      rw [h2]
      exact (show (α - (2 : ℝ) ^ (-11 : ℤ) * α ^ 2) + (2 : ℝ) ^ (-10 : ℤ) * α ^ 2 <
          αhat + (2 : ℝ) ^ (-10 : ℤ) * α ^ 2 by gcongr).trans h1
    have hsum_eq : ∑ x ∈ B₁', (if (x, y) ∈ A then (1 : ℝ) else 0) =
        ((B₁'.filter fun x => (x, y) ∈ A).card : ℝ) := by
      rw [card_filter, Nat.cast_sum]
      exact sum_congr rfl fun x _ => by
        split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero]
    rw [hsum_eq]
    exact ((lt_div_iff₀ hB₁'_pos).mp hdens_y).le
  calc (α + (2 : ℝ) ^ (-11 : ℤ) * α ^ 2) * ((B₁'.card : ℝ) * (B₂'.card : ℝ))
      = ∑ _y ∈ B₂', (α + (2 : ℝ) ^ (-11 : ℤ) * α ^ 2) * (B₁'.card : ℝ) := by
        rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ y ∈ B₂', ∑ x ∈ B₁', if (x, y) ∈ A then (1 : ℝ) else 0 := sum_le_sum hrow_ge

/-- Box-norm-free `+2⁻¹¹ α²` sub-rectangle density increment for corner-free sets in
Fourier-uniform product sets `B₁ × B₂ ⊆ (Fin m → ZMod p)²`. -/
private lemma exists_subrect_sq_increment_of_isCornerFree (p m : ℕ) [NeZero p]
    {B₁ B₂ : Finset (Fin m → ZMod p)} (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty)
    {A : Finset ((Fin m → ZMod p) × (Fin m → ZMod p))} (hsub : A ⊆ B₁ ×ˢ B₂) (hA : A.Nonempty)
    (hcf : IsCornerFree (A : Set ((Fin m → ZMod p) × (Fin m → ZMod p))))
    {η : ℝ} (hη_nn : 0 ≤ η) (hu₁ : IsFourierUniform p m B₁ η) (hu₂ : IsFourierUniform p m B₂ η)
    (hH1 :
      let N : ℝ := (p : ℝ) ^ m
      let β₁ : ℝ := (B₁.card : ℝ) / N
      let β₂ : ℝ := (B₂.card : ℝ) / N
      let α : ℝ := (A.card : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ))
      8 ≤ α ^ 2 * β₁ * β₂ * N)
    (hH2 :
      let N : ℝ := (p : ℝ) ^ m
      let β₁ : ℝ := (B₁.card : ℝ) / N
      let β₂ : ℝ := (B₂.card : ℝ) / N
      let α : ℝ := (A.card : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ))
      η ≤ (2 : ℝ) ^ (-24 : ℤ) * α ^ 6 * (β₁ * β₂) * Real.sqrt (β₁ * β₂)) :
    let α : ℝ := (A.card : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ))
    ∃ (B₁' B₂' : Finset (Fin m → ZMod p)),
      B₁' ⊆ B₁ ∧ B₂' ⊆ B₂ ∧ B₁'.Nonempty ∧ B₂'.Nonempty ∧
      α + (2 : ℝ) ^ (-11 : ℤ) * α ^ 2 ≤
        ((A.filter fun q => q.1 ∈ B₁' ∧ q.2 ∈ B₂').card : ℝ) /
          ((B₁'.card : ℝ) * (B₂'.card : ℝ)) ∧
      (1 / 2 : ℝ) * α ≤ (B₁'.card : ℝ) / (B₁.card : ℝ) ∧
      (2 : ℝ) ^ (-25 : ℤ) * α ^ 5 ≤ (B₂'.card : ℝ) / (B₂.card : ℝ) := by
  classical
  intro α
  dsimp only at hH1 hH2
  let G := Fin m → ZMod p
  set N : ℝ := (p : ℝ) ^ m
  set m₁ : ℝ := (B₁.card : ℝ)
  set m₂ : ℝ := (B₂.card : ℝ)
  set β₁ : ℝ := m₁ / N
  set β₂ : ℝ := m₂ / N
  have hN_pos : 0 < N := pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))) m
  have hm₁ : 0 < m₁ := Nat.cast_pos.mpr hB₁.card_pos
  have hm₂ : 0 < m₂ := Nat.cast_pos.mpr hB₂.card_pos
  have hβ₁_pos : 0 < β₁ := div_pos hm₁ hN_pos
  have hβ₂_pos : 0 < β₂ := div_pos hm₂ hN_pos
  have hβ₁_le : β₁ ≤ 1 := by
    refine (div_le_one hN_pos).mpr ?_
    dsimp only [m₁, N]
    rw [← card_vec_zmod p m]
    exact Nat.cast_le.mpr (card_le_univ B₁)
  have hβ₂_le : β₂ ≤ 1 := by
    refine (div_le_one hN_pos).mpr ?_
    dsimp only [m₂, N]
    rw [← card_vec_zmod p m]
    exact Nat.cast_le.mpr (card_le_univ B₂)
  have hα_pos : 0 < α := div_pos (Nat.cast_pos.mpr hA.card_pos) (mul_pos hm₁ hm₂)
  have hα_le : α ≤ 1 := by
    refine (div_le_one (mul_pos hm₁ hm₂)).mpr ?_
    have hle := card_le_card hsub
    rw [card_product] at hle
    dsimp only [m₁, m₂]
    exact_mod_cast hle
  let C : G → Finset G := fun y => B₁.filter fun x => (x, y) ∈ A
  have hC_card_le : ∀ y, ((C y).card : ℝ) ≤ m₁ := fun y =>
    Nat.cast_le.mpr (card_filter_le _ _)
  have hsum_C_eq : ∀ S : Finset G, S ⊆ B₂ →
      ((A.filter fun q => q.1 ∈ B₁ ∧ q.2 ∈ S).card : ℝ) = ∑ y ∈ S, ((C y).card : ℝ) := by
    intro S _
    rw [card_filter_rect_eq_sum, sum_comm]
    refine sum_congr rfl fun y _ => ?_
    dsimp only [C]
    rw [card_filter, Nat.cast_sum]
    exact sum_congr rfl fun x _ => by split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero]
  have hsum_C_all : ∑ y ∈ B₂, ((C y).card : ℝ) = α * m₁ * m₂ := by
    rw [← hsum_C_eq B₂ Subset.rfl]
    have hfil : (A.filter fun q => q.1 ∈ B₁ ∧ q.2 ∈ B₂) = A :=
      filter_true_of_mem fun q hq => mem_product.mp (hsub hq)
    rw [hfil, mul_assoc]
    exact (div_mul_cancel₀ _ (mul_ne_zero hm₁.ne' hm₂.ne')).symm
  have hα5_le_α2 : α ^ 5 ≤ α ^ 2 := pow_le_pow_of_le_one hα_pos.le hα_le (by decide)
  have hα5_le_1 : α ^ 5 ≤ 1 := pow_le_one₀ hα_pos.le hα_le
  -- Branch 1: Heavy columns `B₂_hi := {y ∈ B₂ : 2 * α * m₁ ≤ |C y|}`
  set B₂hi : Finset G := B₂.filter fun y => 2 * α * m₁ ≤ ((C y).card : ℝ)
  by_cases hB1 : (2 : ℝ) ^ (-11 : ℤ) * α ^ 2 * m₂ ≤ (B₂hi.card : ℝ)
  · have hhi_ne : B₂hi.Nonempty := by
      have hpos : (0 : ℝ) < (B₂hi.card : ℝ) :=
        lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hα_pos)) hm₂) hB1
      exact card_pos.mp (Nat.cast_pos.mp hpos)
    have hα_half : α ≤ 1 / 2 := by
      obtain ⟨y₀, hy₀⟩ := hhi_ne
      have h1 : 2 * α * m₁ ≤ ((C y₀).card : ℝ) := (mem_filter.mp hy₀).2
      have h2 := hC_card_le y₀
      nlinarith
    refine ⟨B₁, B₂hi, Subset.rfl, filter_subset _ _, hB₁, hhi_ne, ?_, ?_, ?_⟩
    · rw [hsum_C_eq B₂hi (filter_subset _ _)]
      have hhi_pos : (0 : ℝ) < (B₂hi.card : ℝ) := Nat.cast_pos.mpr hhi_ne.card_pos
      rw [le_div_iff₀ (mul_pos hm₁ hhi_pos)]
      have hsum_ge : 2 * α * m₁ * (B₂hi.card : ℝ) ≤ ∑ y ∈ B₂hi, ((C y).card : ℝ) := by
        calc 2 * α * m₁ * (B₂hi.card : ℝ)
            = ∑ _y ∈ B₂hi, 2 * α * m₁ := by rw [sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ y ∈ B₂hi, ((C y).card : ℝ) := sum_le_sum fun y hy => (mem_filter.mp hy).2
      have hinc : α + (2 : ℝ) ^ (-11 : ℤ) * α ^ 2 ≤ 2 * α := by
        have h1 : (2 : ℝ) ^ (-11 : ℤ) ≤ 1 := by norm_num
        nlinarith [sq_nonneg α]
      have hmul := mul_le_mul_of_nonneg_right hinc (mul_pos hm₁ hhi_pos).le
      linarith
    · rw [div_self hm₁.ne']; linarith
    · rw [le_div_iff₀ hm₂]
      have hpow : (2 : ℝ) ^ (-25 : ℤ) * α ^ 5 ≤ (2 : ℝ) ^ (-11 : ℤ) * α ^ 2 := by
        have h2 : (2 : ℝ) ^ (-25 : ℤ) ≤ (2 : ℝ) ^ (-11 : ℤ) := by norm_num
        have h3 : (0 : ℝ) < (2 : ℝ) ^ (-11 : ℤ) := by norm_num
        have h4 : (0 : ℝ) ≤ α ^ 5 := pow_nonneg hα_pos.le 5
        nlinarith
      have hmul := mul_le_mul_of_nonneg_right hpow hm₂.le
      linarith
  · -- Branch 2: Prune heavy columns
    push Not at hB1
    set B₂mid : Finset G := B₂ \ B₂hi
    have hmid_sub : B₂mid ⊆ B₂ := sdiff_subset
    have hdisj_hi : Disjoint B₂mid B₂hi := disjoint_sdiff_self_left
    have hunion_hi : B₂mid ∪ B₂hi = B₂ := sdiff_union_of_subset (filter_subset _ _)
    have hmid_card : (B₂mid.card : ℝ) + (B₂hi.card : ℝ) = m₂ := by
      have hnat : B₂mid.card + B₂hi.card = B₂.card := by
        rw [← card_union_of_disjoint hdisj_hi, hunion_hi]
      dsimp only [m₂]
      exact_mod_cast hnat
    have hmid_gt : (7 / 8 : ℝ) * m₂ < (B₂mid.card : ℝ) := by
      have h1 : (2 : ℝ) ^ (-11 : ℤ) * α ^ 2 ≤ 1 / 8 := by
        have ha2 : α ^ 2 ≤ 1 := pow_le_one₀ hα_pos.le hα_le
        have h2 : (2 : ℝ) ^ (-11 : ℤ) < 1 / 8 := by norm_num
        have h3 : (0 : ℝ) < (2 : ℝ) ^ (-11 : ℤ) := by norm_num
        nlinarith
      have hhi_lt : (B₂hi.card : ℝ) < (1 / 8 : ℝ) * m₂ :=
        lt_of_lt_of_le hB1 (mul_le_mul_of_nonneg_right h1 hm₂.le)
      linarith
    have hmid_ne : B₂mid.Nonempty := by
      have hpos : (0 : ℝ) < (B₂mid.card : ℝ) := lt_trans (mul_pos (by norm_num) hm₂) hmid_gt
      exact card_pos.mp (Nat.cast_pos.mp hpos)
    have hmid_pos : (0 : ℝ) < (B₂mid.card : ℝ) := Nat.cast_pos.mpr hmid_ne.card_pos
    have hmid_le : (B₂mid.card : ℝ) ≤ m₂ := Nat.cast_le.mpr (card_le_card hmid_sub)
    set αmid : ℝ := (∑ y ∈ B₂mid, ((C y).card : ℝ)) / (m₁ * (B₂mid.card : ℝ))
    have hαmid_gt : α - (2 : ℝ) ^ (-11 : ℤ) * α ^ 2 < αmid := by
      have hsplit : ∑ y ∈ B₂mid, ((C y).card : ℝ) + ∑ y ∈ B₂hi, ((C y).card : ℝ) = α * m₁ * m₂ := by
        rw [← sum_union hdisj_hi, hunion_hi, hsum_C_all]
      have hhi_sum : ∑ y ∈ B₂hi, ((C y).card : ℝ) ≤ m₁ * (B₂hi.card : ℝ) := by
        calc ∑ y ∈ B₂hi, ((C y).card : ℝ) ≤ ∑ _y ∈ B₂hi, m₁ := sum_le_sum fun y _ => hC_card_le y
          _ = m₁ * (B₂hi.card : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
      have hαsub_pos : 0 < α - (2 : ℝ) ^ (-11 : ℤ) * α ^ 2 := by
        have h1 : (2 : ℝ) ^ (-11 : ℤ) * α ≤ 1 / 2 :=
          (mul_le_of_le_one_right (by norm_num) hα_le).trans (by norm_num)
        have h2 : (2 : ℝ) ^ (-11 : ℤ) * α ^ 2 ≤ (1 / 2 : ℝ) * α := by
          rw [sq, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right h1 hα_pos.le
        exact sub_pos.mpr (h2.trans_lt (by linarith only [hα_pos]))
      rw [lt_div_iff₀ (mul_pos hm₁ hmid_pos)]
      have hhi_bound : ∑ y ∈ B₂hi, ((C y).card : ℝ) < (2 : ℝ) ^ (-11 : ℤ) * α ^ 2 * m₁ * m₂ := by
        have h1 := mul_lt_mul_of_pos_left hB1 hm₁
        linarith only [hhi_sum, h1]
      have hmid_lb : (α - (2 : ℝ) ^ (-11 : ℤ) * α ^ 2) * (m₁ * m₂) <
          ∑ y ∈ B₂mid, ((C y).card : ℝ) := by linarith only [hsplit, hhi_bound]
      have hmono : (α - (2 : ℝ) ^ (-11 : ℤ) * α ^ 2) * (m₁ * (B₂mid.card : ℝ)) ≤
          (α - (2 : ℝ) ^ (-11 : ℤ) * α ^ 2) * (m₁ * m₂) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmid_le hm₁.le) hαsub_pos.le
      linarith only [hmid_lb, hmono]
    by_cases hB2 : α + (2 : ℝ) ^ (-11 : ℤ) * α ^ 2 ≤ αmid
    · refine ⟨B₁, B₂mid, Subset.rfl, hmid_sub, hB₁, hmid_ne, ?_, ?_, ?_⟩
      · rw [hsum_C_eq B₂mid hmid_sub]; exact hB2
      · rw [div_self hm₁.ne']; linarith only [hα_le]
      · rw [le_div_iff₀ hm₂]
        have h1 : (2 : ℝ) ^ (-25 : ℤ) * α ^ 5 ≤ 7 / 8 :=
          mul_le_of_le_one_right (by norm_num) hα5_le_1 |>.trans (by norm_num)
        exact (mul_le_mul_of_nonneg_right h1 hm₂.le).trans hmid_gt.le
    · -- Branch 3: Prune low columns
      push Not at hB2
      set B₂lo : Finset G := B₂mid.filter fun y =>
        ((C y).card : ℝ) < (α - (2 : ℝ) ^ (-7 : ℤ) * α ^ 2) * m₁
      set B₂hat : Finset G := B₂mid \ B₂lo
      have hhat_sub_mid : B₂hat ⊆ B₂mid := sdiff_subset
      have hhat_sub : B₂hat ⊆ B₂ := hhat_sub_mid.trans hmid_sub
      have hdisj_lo : Disjoint B₂hat B₂lo := disjoint_sdiff_self_left
      have hunion_lo : B₂hat ∪ B₂lo = B₂mid := sdiff_union_of_subset (filter_subset _ _)
      have hlo_card : (B₂hat.card : ℝ) + (B₂lo.card : ℝ) = (B₂mid.card : ℝ) := by
        have hnat : B₂hat.card + B₂lo.card = B₂mid.card := by
          rw [← card_union_of_disjoint hdisj_lo, hunion_lo]
        exact_mod_cast hnat
      have hsum_mid_eq : ∑ y ∈ B₂hat, ((C y).card : ℝ) + ∑ y ∈ B₂lo, ((C y).card : ℝ) =
          αmid * m₁ * (B₂mid.card : ℝ) := by
        rw [← sum_union hdisj_lo, hunion_lo, mul_assoc]
        exact (div_mul_cancel₀ _ (mul_ne_zero hm₁.ne' hmid_pos.ne')).symm
      clear_value αmid
      by_cases hB3 : (3 / 8 : ℝ) * (B₂mid.card : ℝ) ≤ (B₂lo.card : ℝ)
      · have hlo_ne : B₂lo.Nonempty := by
          have hpos : (0 : ℝ) < (B₂lo.card : ℝ) :=
            lt_of_lt_of_le (mul_pos (by norm_num) hmid_pos) hB3
          exact card_pos.mp (Nat.cast_pos.mp hpos)
        have hlo_sum_lt : ∑ y ∈ B₂lo, ((C y).card : ℝ) <
            (α - (2 : ℝ) ^ (-7 : ℤ) * α ^ 2) * m₁ * (B₂lo.card : ℝ) := by
          calc ∑ y ∈ B₂lo, ((C y).card : ℝ)
              < ∑ _y ∈ B₂lo, (α - (2 : ℝ) ^ (-7 : ℤ) * α ^ 2) * m₁ :=
                sum_lt_sum_of_nonempty hlo_ne fun y hy => (mem_filter.mp hy).2
            _ = (α - (2 : ℝ) ^ (-7 : ℤ) * α ^ 2) * m₁ * (B₂lo.card : ℝ) := by
                rw [sum_const, nsmul_eq_mul]; ring
        have hhat_sum_gt : (α - (2 : ℝ) ^ (-11 : ℤ) * α ^ 2) * m₁ * (B₂hat.card : ℝ) +
            ((2 : ℝ) ^ (-7 : ℤ) - (2 : ℝ) ^ (-11 : ℤ)) * α ^ 2 * m₁ * (B₂lo.card : ℝ) <
            ∑ y ∈ B₂hat, ((C y).card : ℝ) := by
          have h1 : (α - (2 : ℝ) ^ (-11 : ℤ) * α ^ 2) * m₁ * ((B₂hat.card : ℝ) + (B₂lo.card : ℝ)) <
              αmid * m₁ * (B₂mid.card : ℝ) := by
            rw [hlo_card]
            have h2 := mul_lt_mul_of_pos_right hαmid_gt (mul_pos hm₁ hmid_pos)
            linarith only [h2]
          have h3 : (α - (2 : ℝ) ^ (-11 : ℤ) * α ^ 2) * m₁ * ((B₂hat.card : ℝ) + (B₂lo.card : ℝ)) -
              (α - (2 : ℝ) ^ (-7 : ℤ) * α ^ 2) * m₁ * (B₂lo.card : ℝ) =
              (α - (2 : ℝ) ^ (-11 : ℤ) * α ^ 2) * m₁ * (B₂hat.card : ℝ) +
              ((2 : ℝ) ^ (-7 : ℤ) - (2 : ℝ) ^ (-11 : ℤ)) * α ^ 2 * m₁ * (B₂lo.card : ℝ) := by ring
          linarith only [h1, h3, hsum_mid_eq, hlo_sum_lt]
        have hhat_sum_le : ∑ y ∈ B₂hat, ((C y).card : ℝ) ≤ m₁ * (B₂hat.card : ℝ) := by
          calc ∑ y ∈ B₂hat, ((C y).card : ℝ) ≤ ∑ _y ∈ B₂hat, m₁ :=
                sum_le_sum fun y _ => hC_card_le y
            _ = m₁ * (B₂hat.card : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
        have hαsub_pos : 0 < α - (2 : ℝ) ^ (-11 : ℤ) * α ^ 2 := by
          have h1 : (2 : ℝ) ^ (-11 : ℤ) * α ≤ 1 / 2 :=
            (mul_le_of_le_one_right (by norm_num) hα_le).trans (by norm_num)
          have h2 : (2 : ℝ) ^ (-11 : ℤ) * α ^ 2 ≤ (1 / 2 : ℝ) * α := by
            rw [sq, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right h1 hα_pos.le
          exact sub_pos.mpr (h2.trans_lt (by linarith only [hα_pos]))
        have hhat_card_gt : (2 : ℝ) ^ (-25 : ℤ) * α ^ 5 * m₂ < (B₂hat.card : ℝ) := by
          have h1 : ((2 : ℝ) ^ (-7 : ℤ) - (2 : ℝ) ^ (-11 : ℤ)) * α ^ 2 * (B₂lo.card : ℝ) <
              (B₂hat.card : ℝ) := by
            have hnn : 0 ≤ (α - (2 : ℝ) ^ (-11 : ℤ) * α ^ 2) * m₁ * (B₂hat.card : ℝ) :=
              mul_nonneg (mul_nonneg hαsub_pos.le hm₁.le) (Nat.cast_nonneg _)
            have hmul :
                m₁ * (((2 : ℝ) ^ (-7 : ℤ) - (2 : ℝ) ^ (-11 : ℤ)) * α ^ 2 * (B₂lo.card : ℝ)) <
                m₁ * (B₂hat.card : ℝ) := by
              have htmp :
                  ((2 : ℝ) ^ (-7 : ℤ) - (2 : ℝ) ^ (-11 : ℤ)) * α ^ 2 * m₁ * (B₂lo.card : ℝ) <
                  m₁ * (B₂hat.card : ℝ) := by linarith only [hhat_sum_gt, hhat_sum_le, hnn]
              linarith only [htmp]
            exact lt_of_mul_lt_mul_left hmul hm₁.le
          have hconst : (2 : ℝ) ^ (-25 : ℤ) <
              ((2 : ℝ) ^ (-7 : ℤ) - (2 : ℝ) ^ (-11 : ℤ)) * (3 / 8 : ℝ) * (7 / 8 : ℝ) := by
            norm_num
          have hlo_gt : (3 / 8 : ℝ) * (7 / 8 : ℝ) * m₂ < (B₂lo.card : ℝ) := by
            have h38 := mul_lt_mul_of_pos_left hmid_gt (by norm_num : (0 : ℝ) < 3 / 8)
            linarith only [h38, hB3]
          have h2 : (2 : ℝ) ^ (-25 : ℤ) * α ^ 2 * m₂ <
              ((2 : ℝ) ^ (-7 : ℤ) - (2 : ℝ) ^ (-11 : ℤ)) * α ^ 2 * (B₂lo.card : ℝ) := by
            have hcoef_pos : (0 : ℝ) < (2 : ℝ) ^ (-7 : ℤ) - (2 : ℝ) ^ (-11 : ℤ) := by norm_num
            have h3 : 0 < ((2 : ℝ) ^ (-7 : ℤ) - (2 : ℝ) ^ (-11 : ℤ)) * α ^ 2 :=
              mul_pos hcoef_pos (sq_pos_of_pos hα_pos)
            have ha := mul_lt_mul_of_pos_left hlo_gt h3
            have hb := mul_lt_mul_of_pos_right hconst (mul_pos (sq_pos_of_pos hα_pos) hm₂)
            calc (2 : ℝ) ^ (-25 : ℤ) * α ^ 2 * m₂
                = (2 : ℝ) ^ (-25 : ℤ) * (α ^ 2 * m₂) := by ring
              _ < ((2 : ℝ) ^ (-7 : ℤ) - (2 : ℝ) ^ (-11 : ℤ)) * (3 / 8 : ℝ) * (7 / 8 : ℝ) *
                    (α ^ 2 * m₂) := hb
              _ = ((2 : ℝ) ^ (-7 : ℤ) - (2 : ℝ) ^ (-11 : ℤ)) * α ^ 2 *
                    ((3 / 8 : ℝ) * (7 / 8 : ℝ) * m₂) := by ring
              _ < ((2 : ℝ) ^ (-7 : ℤ) - (2 : ℝ) ^ (-11 : ℤ)) * α ^ 2 * (B₂lo.card : ℝ) := ha
          have h52 : (2 : ℝ) ^ (-25 : ℤ) * α ^ 5 * m₂ ≤ (2 : ℝ) ^ (-25 : ℤ) * α ^ 2 * m₂ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hα5_le_α2 (by norm_num)) hm₂.le
          exact lt_of_le_of_lt h52 (h2.trans h1)
        have hhat_ne : B₂hat.Nonempty := by
          have hpos : (0 : ℝ) < (B₂hat.card : ℝ) := lt_trans (by positivity) hhat_card_gt
          exact card_pos.mp (Nat.cast_pos.mp hpos)
        have hhat_pos : (0 : ℝ) < (B₂hat.card : ℝ) := Nat.cast_pos.mpr hhat_ne.card_pos
        refine ⟨B₁, B₂hat, Subset.rfl, hhat_sub, hB₁, hhat_ne, ?_, ?_, ?_⟩
        · rw [hsum_C_eq B₂hat hhat_sub, le_div_iff₀ (mul_pos hm₁ hhat_pos)]
          have hratio : (3 / 5 : ℝ) * (B₂hat.card : ℝ) ≤ (B₂lo.card : ℝ) := by
            linarith only [hlo_card, hB3]
          have hcoef : (2 : ℝ) ^ (-11 : ℤ) ≤ -(2 : ℝ) ^ (-11 : ℤ) +
              (3 / 5 : ℝ) * ((2 : ℝ) ^ (-7 : ℤ) - (2 : ℝ) ^ (-11 : ℤ)) := by norm_num
          have hcoef_pos : (0 : ℝ) < (2 : ℝ) ^ (-7 : ℤ) - (2 : ℝ) ^ (-11 : ℤ) := by norm_num
          have hring : (α + (-(2 : ℝ) ^ (-11 : ℤ) +
              (3 / 5 : ℝ) * ((2 : ℝ) ^ (-7 : ℤ) - (2 : ℝ) ^ (-11 : ℤ))) * α ^ 2) *
              (m₁ * (B₂hat.card : ℝ)) =
              (α - (2 : ℝ) ^ (-11 : ℤ) * α ^ 2) * m₁ * (B₂hat.card : ℝ) +
              ((2 : ℝ) ^ (-7 : ℤ) - (2 : ℝ) ^ (-11 : ℤ)) * α ^ 2 * m₁ *
                ((3 / 5 : ℝ) * (B₂hat.card : ℝ)) := by ring
          have hring2 : (α + (2 : ℝ) ^ (-11 : ℤ) * α ^ 2) * (m₁ * (B₂hat.card : ℝ)) ≤
              (α + (-(2 : ℝ) ^ (-11 : ℤ) +
                (3 / 5 : ℝ) * ((2 : ℝ) ^ (-7 : ℤ) - (2 : ℝ) ^ (-11 : ℤ))) * α ^ 2) *
                (m₁ * (B₂hat.card : ℝ)) := by gcongr
          have hstep1' : (α - (2 : ℝ) ^ (-11 : ℤ) * α ^ 2) * m₁ * (B₂hat.card : ℝ) +
              ((2 : ℝ) ^ (-7 : ℤ) - (2 : ℝ) ^ (-11 : ℤ)) * α ^ 2 * m₁ *
                ((3 / 5 : ℝ) * (B₂hat.card : ℝ)) ≤
              (α - (2 : ℝ) ^ (-11 : ℤ) * α ^ 2) * m₁ * (B₂hat.card : ℝ) +
              ((2 : ℝ) ^ (-7 : ℤ) - (2 : ℝ) ^ (-11 : ℤ)) * α ^ 2 * m₁ * (B₂lo.card : ℝ) := by
            gcongr
          exact ((hring2.trans_eq hring).trans hstep1').trans hhat_sum_gt.le
        · rw [div_self hm₁.ne']; linarith only [hα_le]
        · rw [le_div_iff₀ hm₂]; linarith only [hhat_card_gt]
      · -- Branch 4: Two-way controlled columns — main square-density increment step
        push Not at hB3
        have hhat_gt_half : (1 / 2 : ℝ) * m₂ < (B₂hat.card : ℝ) := by
          linarith only [hlo_card, hB3, hmid_gt]
        have hhat_ne : B₂hat.Nonempty := by
          have hpos : (0 : ℝ) < (B₂hat.card : ℝ) :=
            lt_trans (mul_pos (by norm_num) hm₂) hhat_gt_half
          exact card_pos.mp (Nat.cast_pos.mp hpos)
        have hhat_pos : (0 : ℝ) < (B₂hat.card : ℝ) := Nat.cast_pos.mpr hhat_ne.card_pos
        have hhat_le : (B₂hat.card : ℝ) ≤ m₂ := Nat.cast_le.mpr (card_le_card hhat_sub)
        set β₂hat : ℝ := (B₂hat.card : ℝ) / N
        have hβ₂hat_gt : (1 / 2 : ℝ) * β₂ < β₂hat := by
          dsimp only [β₂, β₂hat]
          rw [← mul_div_assoc]
          exact (div_lt_div_iff_of_pos_right hN_pos).mpr hhat_gt_half
        have hβ₂hat_le : β₂hat ≤ β₂ := div_le_div_of_nonneg_right hhat_le hN_pos.le
        have hβ₂hat_pos : 0 < β₂hat := by linarith only [hβ₂_pos, hβ₂hat_gt]
        set Ahat : Finset (G × G) := A.filter fun q => q.1 ∈ B₁ ∧ q.2 ∈ B₂hat
        have hAhat_sub : Ahat ⊆ B₁ ×ˢ B₂hat := fun q hq => mem_product.mpr (mem_filter.mp hq).2
        have hAhat_card : (Ahat.card : ℝ) = ∑ y ∈ B₂hat, ((C y).card : ℝ) :=
          hsum_C_eq B₂hat hhat_sub
        set αhat : ℝ := (Ahat.card : ℝ) / (m₁ * (B₂hat.card : ℝ))
        have hαhat_ge_mid : αmid ≤ αhat := by
          have hlo_le : ∑ y ∈ B₂lo, ((C y).card : ℝ) ≤ αmid * m₁ * (B₂lo.card : ℝ) := by
            calc ∑ y ∈ B₂lo, ((C y).card : ℝ)
                ≤ ∑ _y ∈ B₂lo, αmid * m₁ := sum_le_sum fun y hy => by
                  have hlt := (mem_filter.mp hy).2
                  have hcmp : (2 : ℝ) ^ (-11 : ℤ) * α ^ 2 ≤ (2 : ℝ) ^ (-7 : ℤ) * α ^ 2 :=
                    mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg α)
                  have h1 : α - (2 : ℝ) ^ (-7 : ℤ) * α ^ 2 < αmid := by
                    linarith only [hαmid_gt, hcmp]
                  have h2 := mul_lt_mul_of_pos_right h1 hm₁
                  linarith only [hlt, h2]
              _ = αmid * m₁ * (B₂lo.card : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
          dsimp only [αhat]
          rw [hAhat_card, le_div_iff₀ (mul_pos hm₁ hhat_pos)]
          have hring : αmid * (m₁ * (B₂hat.card : ℝ)) + αmid * m₁ * (B₂lo.card : ℝ) =
              αmid * m₁ * ((B₂hat.card : ℝ) + (B₂lo.card : ℝ)) := by ring
          rw [hlo_card] at hring
          linarith only [hsum_mid_eq, hlo_le, hring]
        have hαhat_gt : α - (2 : ℝ) ^ (-11 : ℤ) * α ^ 2 < αhat :=
          lt_of_lt_of_le hαmid_gt hαhat_ge_mid
        by_cases hB4a : α + (2 : ℝ) ^ (-11 : ℤ) * α ^ 2 ≤ αhat
        · refine ⟨B₁, B₂hat, Subset.rfl, hhat_sub, hB₁, hhat_ne, hB4a, ?_, ?_⟩
          · rw [div_self hm₁.ne']; linarith only [hα_le]
          · rw [le_div_iff₀ hm₂]
            have h1 : (2 : ℝ) ^ (-25 : ℤ) * α ^ 5 ≤ 1 / 2 :=
              (mul_le_of_le_one_right (by norm_num) hα5_le_1).trans (by norm_num)
            exact (mul_le_mul_of_nonneg_right h1 hm₂.le).trans hhat_gt_half.le
        · push Not at hB4a
          have hαhat_gt_1516 : (15 / 16 : ℝ) * α < αhat := by
            have h1 : (2 : ℝ) ^ (-11 : ℤ) * α ≤ 1 / 16 :=
              (mul_le_of_le_one_right (by norm_num) hα_le).trans (by norm_num)
            have h2 : (2 : ℝ) ^ (-11 : ℤ) * α ^ 2 ≤ (1 / 16 : ℝ) * α := by
              rw [sq, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right h1 hα_pos.le
            calc (15 / 16 : ℝ) * α = α - (1 / 16 : ℝ) * α := by ring
              _ ≤ α - (2 : ℝ) ^ (-11 : ℤ) * α ^ 2 := sub_le_sub_left h2 α
              _ < αhat := hαhat_gt
          have hαhat_pos : 0 < αhat := lt_trans (mul_pos (by norm_num) hα_pos) hαhat_gt_1516
          have hαhat_le1 : αhat ≤ 1 := by
            refine (div_le_one (mul_pos hm₁ hhat_pos)).mpr ?_
            have hle := card_le_card hAhat_sub
            rw [card_product] at hle
            dsimp only [m₁]
            exact_mod_cast hle
          have hP1 : ∀ y ∈ B₂hat,
              (1 / 2 : ℝ) * α * m₁ < ((C y).card : ℝ) ∧
              (α - (2 : ℝ) ^ (-7 : ℤ) * α ^ 2) * m₁ ≤ ((C y).card : ℝ) ∧
              ((C y).card : ℝ) < 2 * α * m₁ := by
            intro y hy
            have hy_mid : y ∈ B₂mid := (mem_sdiff.mp hy).1
            have hy_not_lo : y ∉ B₂lo := (mem_sdiff.mp hy).2
            have hy_not_hi : y ∉ B₂hi := (mem_sdiff.mp hy_mid).2
            have hge : (α - (2 : ℝ) ^ (-7 : ℤ) * α ^ 2) * m₁ ≤ ((C y).card : ℝ) :=
              le_of_not_gt fun h => hy_not_lo (mem_filter.mpr ⟨hy_mid, h⟩)
            have hlt : ((C y).card : ℝ) < 2 * α * m₁ :=
              lt_of_not_ge fun h => hy_not_hi (mem_filter.mpr ⟨hmid_sub hy_mid, h⟩)
            have hhalf : (1 / 2 : ℝ) * α * m₁ < (α - (2 : ℝ) ^ (-7 : ℤ) * α ^ 2) * m₁ := by
              have h1 : (2 : ℝ) ^ (-7 : ℤ) * α < 1 / 2 :=
                (mul_le_of_le_one_right (by norm_num) hα_le).trans_lt (by norm_num)
              have h2 : (2 : ℝ) ^ (-7 : ℤ) * α ^ 2 < (1 / 2 : ℝ) * α := by
                rw [sq, ← mul_assoc]
                exact mul_lt_mul_of_pos_right h1 hα_pos
              have h3 : (1 / 2 : ℝ) * α < α - (2 : ℝ) ^ (-7 : ℤ) * α ^ 2 := by
                linarith only [h2]
              exact mul_lt_mul_of_pos_right h3 hm₁
            exact ⟨lt_of_lt_of_le hhalf hge, hge, hlt⟩
          obtain ⟨hEhat_gt_225, hJS_ge⟩ :=
            sq_inc_branch4_parseval p m hB₁ hB₂ hhat_sub hhat_ne hhat_gt_half hsub hA hcf
              hη_nn hu₂ hH1 hH2 hαhat_gt_1516
          exact sq_inc_branch4_extract p m hB₁ hB₂ hhat_sub hhat_ne hsub hA hη_nn hu₁ hH2
            hαhat_gt hB4a hαhat_gt_1516 hP1 hEhat_gt_225 hJS_ge

/-! ### Section 5: All-prime Bhattacharyya hyperplane regularizer -/

private def hyperplaneEquiv {p m' : ℕ} [Fact p.Prime] (r : Fin (m' + 1) → ZMod p)
    (i₀ : Fin (m' + 1)) (hr : r i₀ ≠ 0) :
    (ZMod p × (Fin m' → ZMod p)) ≃ (Fin (m' + 1) → ZMod p) where
  toFun ax := i₀.insertNth
    ((r i₀)⁻¹ * (ax.1 - ∑ j : Fin m', r (i₀.succAbove j) * ax.2 j)) ax.2
  invFun x := (∑ i : Fin (m' + 1), r i * x i, fun j => x (i₀.succAbove j))
  left_inv ax := by
    have hinv : r i₀ * (r i₀)⁻¹ = 1 := mul_inv_cancel₀ hr
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [Fin.sum_univ_succAbove _ i₀]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      calc r i₀ * ((r i₀)⁻¹ * (ax.1 - ∑ j : Fin m', r (i₀.succAbove j) * ax.2 j)) +
            ∑ j : Fin m', r (i₀.succAbove j) * ax.2 j
          = (r i₀ * (r i₀)⁻¹) * (ax.1 - ∑ j : Fin m', r (i₀.succAbove j) * ax.2 j) +
            ∑ j : Fin m', r (i₀.succAbove j) * ax.2 j := by ring
        _ = ax.1 := by rw [hinv, one_mul, sub_add_cancel]
    · funext j
      simp only [Fin.insertNth_apply_succAbove]
  right_inv x := by
    have hinv : (r i₀)⁻¹ * r i₀ = 1 := inv_mul_cancel₀ hr
    funext i
    refine Fin.succAboveCases i₀ ?_ ?_ i
    · simp only [Fin.insertNth_apply_same]
      rw [Fin.sum_univ_succAbove (fun k => r k * x k) i₀, add_sub_cancel_right]
      calc (r i₀)⁻¹ * (r i₀ * x i₀) = ((r i₀)⁻¹ * r i₀) * x i₀ := by ring
        _ = x i₀ := by rw [hinv, one_mul]
    · intro j
      simp only [Fin.insertNth_apply_succAbove]

private lemma hyperplaneEquiv_add {p m' : ℕ} [Fact p.Prime] (r : Fin (m' + 1) → ZMod p)
    (i₀ : Fin (m' + 1)) (hr : r i₀ ≠ 0) (a : ZMod p) (x' d' : Fin m' → ZMod p) :
    hyperplaneEquiv r i₀ hr (a, x' + d') =
      hyperplaneEquiv r i₀ hr (a, x') + hyperplaneEquiv r i₀ hr (0, d') := by
  funext i
  refine Fin.succAboveCases i₀ ?_ ?_ i
  · simp only [hyperplaneEquiv, Equiv.coe_fn_mk, Pi.add_apply, Fin.insertNth_apply_same]
    have hsum : ∑ j : Fin m', r (i₀.succAbove j) * (x' j + d' j) =
        (∑ j : Fin m', r (i₀.succAbove j) * x' j) +
        (∑ j : Fin m', r (i₀.succAbove j) * d' j) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ => mul_add _ _ _
    rw [hsum]
    ring
  · intro j
    simp only [hyperplaneEquiv, Equiv.coe_fn_mk, Pi.add_apply, Fin.insertNth_apply_succAbove]

private lemma hyperplaneEquiv_zero {p m' : ℕ} [Fact p.Prime] (r : Fin (m' + 1) → ZMod p)
    (i₀ : Fin (m' + 1)) (hr : r i₀ ≠ 0) :
    hyperplaneEquiv r i₀ hr (0, 0) = 0 := by
  funext i
  refine Fin.succAboveCases i₀ ?_ ?_ i
  · simp only [hyperplaneEquiv, Equiv.coe_fn_mk, Pi.zero_apply, Fin.insertNth_apply_same,
      mul_zero, sum_const_zero, sub_self]
  · intro j
    simp only [hyperplaneEquiv, Equiv.coe_fn_mk, Pi.zero_apply, Fin.insertNth_apply_succAbove]

private lemma hyperplaneEquiv_dot {p m' : ℕ} [Fact p.Prime] (r : Fin (m' + 1) → ZMod p)
    (i₀ : Fin (m' + 1)) (hr : r i₀ ≠ 0) (a : ZMod p) (x' : Fin m' → ZMod p) :
    ∑ i : Fin (m' + 1), r i * hyperplaneEquiv r i₀ hr (a, x') i = a := by
  have h := congrArg Prod.fst ((hyperplaneEquiv r i₀ hr).left_inv (a, x'))
  exact h

private lemma avg_sqrt_slice_le (p m' : ℕ) [Fact p.Prime]
    (r : Fin (m' + 1) → ZMod p) (i₀ : Fin (m' + 1)) (hr : r i₀ ≠ 0)
    (B : Finset (Fin (m' + 1) → ZMod p)) :
    let slice : ZMod p → Finset (Fin m' → ZMod p) := fun a =>
      univ.filter fun x' => hyperplaneEquiv r i₀ hr (a, x') ∈ B
    let β : ℝ := (B.card : ℝ) / (p : ℝ) ^ (m' + 1)
    let βs : ZMod p → ℝ := fun a => ((slice a).card : ℝ) / (p : ℝ) ^ m'
    (∑ a : ZMod p, βs a) / (p : ℝ) = β ∧
    (∑ a : ZMod p, Real.sqrt (βs a)) / (p : ℝ) ≤ Real.sqrt β := by
  intro slice β βs
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hsum_card : ∑ a : ZMod p, ((slice a).card : ℝ) = (B.card : ℝ) := by
    norm_cast
    have h1 : B.card = ((univ : Finset (ZMod p × (Fin m' → ZMod p))).filter
        fun ax => hyperplaneEquiv r i₀ hr ax ∈ B).card := by
      refine Finset.card_bij (fun x _ => (hyperplaneEquiv r i₀ hr).symm x) ?_ ?_ ?_
      · intro x hx
        exact mem_filter.mpr ⟨mem_univ _, by simpa only [Equiv.apply_symm_apply] using hx⟩
      · intro x₁ _ x₂ _ h
        exact (hyperplaneEquiv r i₀ hr).symm.injective h
      · intro ax hax
        exact ⟨hyperplaneEquiv r i₀ hr ax, (mem_filter.mp hax).2,
          (hyperplaneEquiv r i₀ hr).left_inv ax⟩
    rw [h1, card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    dsimp only [slice]
    rw [card_filter]
  have havg : (∑ a : ZMod p, βs a) / (p : ℝ) = β := by
    dsimp only [βs, β]
    rw [← sum_div, hsum_card, div_div, ← pow_succ]
  refine ⟨havg, ?_⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod p)) (fun _ => (1 : ℝ))
    (fun a => Real.sqrt (βs a))
  simp only [one_mul, one_pow, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hcs
  have hsq_s : ∑ a : ZMod p, (Real.sqrt (βs a)) ^ 2 = (p : ℝ) * β := by
    have h1 : ∑ a : ZMod p, (Real.sqrt (βs a)) ^ 2 = ∑ a : ZMod p, βs a :=
      sum_congr rfl fun a _ => Real.sq_sqrt (by dsimp only [βs]; positivity)
    rw [h1]
    exact ((div_eq_iff hp_pos.ne').mp havg).trans (mul_comm _ _)
  rw [hsq_s] at hcs
  have hsqrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq (sum_nonneg fun _ _ => Real.sqrt_nonneg _),
    show (p : ℝ) * ((p : ℝ) * β) = (p : ℝ) ^ 2 * β by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp_pos.le] at hsqrt
  exact (div_le_iff₀ hp_pos).mpr (by linarith)

private lemma avg_sqrt_slice_le_bhattacharyya (p m' : ℕ) [Fact p.Prime] [NeZero p]
    (r : Fin (m' + 1) → ZMod p) (i₀ : Fin (m' + 1)) (hr : r i₀ ≠ 0)
    {B : Finset (Fin (m' + 1) → ZMod p)} (hB : B.Nonempty) {κ : ℝ} (hκ_pos : 0 < κ)
    (hbig : κ < ‖fourierHat p (m' + 1) (fun x => if x ∈ B then (1 : ℂ) else 0) r‖) :
    let slice : ZMod p → Finset (Fin m' → ZMod p) := fun a =>
      univ.filter fun x' => hyperplaneEquiv r i₀ hr (a, x') ∈ B
    let β : ℝ := (B.card : ℝ) / (p : ℝ) ^ (m' + 1)
    let βs : ZMod p → ℝ := fun a => ((slice a).card : ℝ) / (p : ℝ) ^ m'
    κ < 2 ∧ (∑ a : ZMod p, Real.sqrt (βs a)) / (p : ℝ) ≤ (1 - κ ^ 2 / 8) * Real.sqrt β := by
  intro slice β βs
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hβ_pos : 0 < β := div_pos (Nat.cast_pos.mpr hB.card_pos) (by positivity)
  have hβ_le : β ≤ 1 := by
    refine (div_le_one (by positivity)).mpr ?_
    rw [← card_vec_zmod p (m' + 1)]
    exact Nat.cast_le.mpr (card_le_univ B)
  have havg := (avg_sqrt_slice_le p m' r i₀ hr B).1
  have hr_ne : r ≠ 0 := fun h0 => hr (by rw [h0]; rfl)
  -- Express `fourierHat 1_B r = fourierHat b_B r` as a `ZMod p` slice sum
  have hhat_eq : fourierHat p (m' + 1) (fun x => if x ∈ B then (1 : ℂ) else 0) r =
      ((p : ℂ))⁻¹ * ∑ a : ZMod p, ((βs a - β : ℝ) : ℂ) * star (ZMod.stdAddChar a) := by
    have hbal : fourierHat p (m' + 1) (fun x => if x ∈ B then (1 : ℂ) else 0) r =
        fourierHat p (m' + 1) (fun x => (((if x ∈ B then (1 : ℝ) else 0) - β : ℝ) : ℂ)) r := by
      dsimp only [fourierHat]
      congr 1
      have hsplit : ∑ x : Fin (m' + 1) → ZMod p,
            (((if x ∈ B then (1 : ℝ) else 0) - β : ℝ) : ℂ) * star (vecChar p (m' + 1) r x) =
          (∑ x : Fin (m' + 1) → ZMod p, (if x ∈ B then (1 : ℂ) else 0) *
            star (vecChar p (m' + 1) r x)) -
          (β : ℂ) * ∑ x : Fin (m' + 1) → ZMod p, vecChar p (m' + 1) (-r) x := by
        simp_rw [Complex.ofReal_sub, sub_mul, sum_sub_distrib, ← mul_sum, ← vecChar_neg_left]
        congr 1
        exact sum_congr rfl fun x _ => by
          split_ifs <;> simp only [Complex.ofReal_one, Complex.ofReal_zero]
      rw [hsplit, sum_vecChar_right, ite_eq_right (neg_ne_zero.mpr hr_ne), mul_zero, sub_zero]
    rw [hbal]
    dsimp only [fourierHat]
    rw [Fintype.sum_equiv (hyperplaneEquiv r i₀ hr).symm _
      (fun ax => (((if hyperplaneEquiv r i₀ hr ax ∈ B then (1 : ℝ) else 0) - β : ℝ) : ℂ) *
        star (ZMod.stdAddChar ax.1)) (fun x => by
          simp only [Equiv.apply_symm_apply]
          congr 2)]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : ZMod p,
        ∑ x' : Fin m' → ZMod p,
          (((if hyperplaneEquiv r i₀ hr (a, x') ∈ B then (1 : ℝ) else 0) - β : ℝ) : ℂ) *
            star (ZMod.stdAddChar a) =
        ((p : ℂ) ^ m') * ((βs a - β : ℝ) : ℂ) * star (ZMod.stdAddChar a) := by
      intro a
      rw [← sum_mul]
      congr 1
      simp_rw [Complex.ofReal_sub, sum_sub_distrib, sum_const, card_univ,
        Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
      have hcard_a : ∑ x' : Fin m' → ZMod p,
          ((if hyperplaneEquiv r i₀ hr (a, x') ∈ B then (1 : ℝ) else 0 : ℝ) : ℂ) =
          ((slice a).card : ℂ) := by
        dsimp only [slice]
        rw [card_filter, Nat.cast_sum]
        exact sum_congr rfl fun x' _ => by
          split_ifs <;>
            simp only [Complex.ofReal_one, Complex.ofReal_zero, Nat.cast_one, Nat.cast_zero]
      rw [hcard_a]
      dsimp only [βs]
      have hpm_ne : (p : ℂ) ^ m' ≠ 0 := pow_ne_zero m' (Nat.cast_ne_zero.mpr hp.ne_zero)
      push_cast
      field_simp [hpm_ne]
    simp_rw [hinner, mul_assoc, ← mul_sum]
    rw [pow_succ, mul_inv]
    have hpm_ne : (p : ℂ) ^ m' ≠ 0 := pow_ne_zero m' (Nat.cast_ne_zero.mpr hp.ne_zero)
    field_simp [hpm_ne]
  have hl1_gt : κ < (∑ a : ZMod p, |βs a - β|) / (p : ℝ) := by
    have hnorm : ‖fourierHat p (m' + 1) (fun x => if x ∈ B then (1 : ℂ) else 0) r‖ ≤
        (∑ a : ZMod p, |βs a - β|) / (p : ℝ) := by
      rw [hhat_eq, norm_mul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ‖∑ a : ZMod p, ((βs a - β : ℝ) : ℂ) * star (ZMod.stdAddChar a)‖
          ≤ ∑ a : ZMod p, ‖((βs a - β : ℝ) : ℂ) * star (ZMod.stdAddChar a)‖ := norm_sum_le _ _
        _ = ∑ a : ZMod p, |βs a - β| := sum_congr rfl fun a _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star,
              ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
    exact lt_of_lt_of_le hbig hnorm
  have hl1_le_2β : (∑ a : ZMod p, |βs a - β|) / (p : ℝ) ≤ 2 * β := by
    have h1 : ∑ a : ZMod p, |βs a - β| ≤ ∑ a : ZMod p, (βs a + β) :=
      sum_le_sum fun a _ => by
        have hnn : 0 ≤ βs a := by dsimp only [βs]; positivity
        rw [abs_le]
        constructor <;> linarith
    have h2 : (∑ a : ZMod p, (βs a + β)) / (p : ℝ) = 2 * β := by
      rw [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, add_div, havg,
        mul_div_cancel_left₀ _ hp_pos.ne']
      ring
    linarith [div_le_div_of_nonneg_right h1 hp_pos.le]
  have hκ_lt2 : κ < 2 := by nlinarith
  refine ⟨hκ_lt2, ?_⟩
  let u : ZMod p → ℝ := fun a => Real.sqrt (βs a / β)
  have hu_nn : ∀ a ∈ (univ : Finset (ZMod p)), 0 ≤ u a := fun _ _ => Real.sqrt_nonneg _
  have hu_sq : (∑ a ∈ (univ : Finset (ZMod p)), u a ^ 2) /
      ((univ : Finset (ZMod p)).card : ℝ) = 1 := by
    rw [card_univ, ZMod.card]
    have h1 : ∑ a : ZMod p, u a ^ 2 = (∑ a : ZMod p, βs a) / β := by
      rw [sum_div]
      exact sum_congr rfl fun a _ =>
        Real.sq_sqrt (div_nonneg (by dsimp only [βs]; positivity) hβ_pos.le)
    rw [h1, div_right_comm, havg, div_self hβ_pos.ne']
  set v : ℝ := κ / β
  have hv_nn : 0 ≤ v := by positivity
  have hu_l1 : v ≤ (∑ a ∈ (univ : Finset (ZMod p)), |u a ^ 2 - 1|) /
      ((univ : Finset (ZMod p)).card : ℝ) := by
    rw [card_univ, ZMod.card]
    have h1 : ∑ a : ZMod p, |u a ^ 2 - 1| = (∑ a : ZMod p, |βs a - β|) / β := by
      rw [sum_div]
      refine sum_congr rfl fun a _ => ?_
      rw [Real.sq_sqrt (div_nonneg (by dsimp only [βs]; positivity) hβ_pos.le),
        show βs a / β - 1 = (βs a - β) / β by field_simp [hβ_pos.ne'],
        abs_div, abs_of_pos hβ_pos]
    rw [h1, div_right_comm]
    exact div_le_div_of_nonneg_right hl1_gt.le hβ_pos.le
  have hbhat := avg_le_one_sub_sq_div_eight_of_l1_sq
    (univ_nonempty : (univ : Finset (ZMod p)).Nonempty)
    u hu_nn hu_sq hv_nn hu_l1
  rw [card_univ, ZMod.card] at hbhat
  have hκ_le_v : κ ≤ v := le_div_iff₀ hβ_pos |>.mpr (by nlinarith)
  have hv_sq : κ ^ 2 ≤ v ^ 2 := by nlinarith
  have hsum_u : (∑ a : ZMod p, Real.sqrt (βs a)) / (p : ℝ) =
      ((∑ a : ZMod p, u a) / (p : ℝ)) * Real.sqrt β := by
    rw [div_mul_eq_mul_div, sum_mul]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    dsimp only [u]
    conv_rhs =>
      rw [Real.sqrt_div (by dsimp only [βs]; positivity),
        div_mul_cancel₀ _ (Real.sqrt_pos.mpr hβ_pos).ne']
  rw [hsum_u]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg β)

/-- All-prime Bhattacharyya hyperplane regularizer on `(Fin m → ZMod p)²`. -/
private lemma exists_regular_subspace_of_isCornerFree (p : ℕ) [Fact p.Prime] [NeZero p] :
    ∀ (m : ℕ) (B₁ B₂ : Finset (Fin m → ZMod p)) (_hB₁ : B₁.Nonempty) (_hB₂ : B₂.Nonempty)
      (A : Finset ((Fin m → ZMod p) × (Fin m → ZMod p))) (_hsub : A ⊆ B₁ ×ˢ B₂)
      (_hcf : IsCornerFree (A : Set ((Fin m → ZMod p) × (Fin m → ZMod p))))
      (αs κ : ℝ) (_hαs_pos : 0 < αs) (_hκ_pos : 0 < κ)
      (_hαs_lt : αs < (A.card : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ))),
      let π : ℝ := ((B₁.card : ℝ) / (p : ℝ) ^ m) * ((B₂.card : ℝ) / (p : ℝ) ^ m)
      let α : ℝ := (A.card : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ))
      let Ω₀ : ℝ := (α - αs) * Real.sqrt π
      ∃ (k : ℕ) (_hk : k ≤ m) (B₁' B₂' : Finset (Fin (m - k) → ZMod p))
        (A' : Finset ((Fin (m - k) → ZMod p) × (Fin (m - k) → ZMod p))),
        B₁'.Nonempty ∧ B₂'.Nonempty ∧ A' ⊆ B₁' ×ˢ B₂' ∧ A'.Nonempty ∧
        IsCornerFree (A' : Set ((Fin (m - k) → ZMod p) × (Fin (m - k) → ZMod p))) ∧
        IsFourierUniform p (m - k) B₁' κ ∧ IsFourierUniform p (m - k) B₂' κ ∧
        let π' : ℝ := ((B₁'.card : ℝ) / (p : ℝ) ^ (m - k)) * ((B₂'.card : ℝ) / (p : ℝ) ^ (m - k))
        let α' : ℝ := (A'.card : ℝ) / ((B₁'.card : ℝ) * (B₂'.card : ℝ))
        αs < α' ∧ Ω₀ ^ 2 * (1 + κ ^ 2 / 8) ^ k ≤ ((α' - αs) * Real.sqrt π') ^ 2 := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  intro m
  induction m with
  | zero =>
      intro B₁ B₂ hB₁ hB₂ A hsub hcf αs κ hαs_pos hκ_pos hαs_lt
      have hA_ne : A.Nonempty := by
        have hpos : (0 : ℝ) < (A.card : ℝ) := by
          have h1 := (lt_div_iff₀ (mul_pos (Nat.cast_pos.mpr hB₁.card_pos)
            (Nat.cast_pos.mpr hB₂.card_pos))).mp (lt_trans hαs_pos hαs_lt)
          linarith
        exact card_pos.mp (Nat.cast_pos.mp hpos)
      have hu : ∀ B : Finset (Fin 0 → ZMod p), IsFourierUniform p 0 B κ := fun B r hr =>
        absurd (funext fun i => i.elim0) hr
      refine ⟨0, le_rfl, B₁, B₂, A, hB₁, hB₂, hsub, hA_ne, hcf, hu B₁, hu B₂, hαs_lt, ?_⟩
      simp only [Nat.sub_zero, pow_zero, mul_one, le_refl]
  | succ m' ih =>
      intro B₁ B₂ hB₁ hB₂ A hsub hcf αs κ hαs_pos hκ_pos hαs_lt
      by_cases hreg : IsFourierUniform p (m' + 1) B₁ κ ∧ IsFourierUniform p (m' + 1) B₂ κ
      · have hA_ne : A.Nonempty := by
          have hpos : (0 : ℝ) < (A.card : ℝ) := by
            have h1 := (lt_div_iff₀ (mul_pos (Nat.cast_pos.mpr hB₁.card_pos)
              (Nat.cast_pos.mpr hB₂.card_pos))).mp (lt_trans hαs_pos hαs_lt)
            linarith
          exact card_pos.mp (Nat.cast_pos.mp hpos)
        refine ⟨0, Nat.zero_le _, B₁, B₂, A, hB₁, hB₂, hsub, hA_ne, hcf, hreg.1, hreg.2, hαs_lt, ?_⟩
        simp only [Nat.sub_zero, pow_zero, mul_one, le_refl]
      · -- At least one of `B₁`, `B₂` violates `κ`-Fourier-uniformity along some `r ≠ 0`
        have hex_slice : ∃ (r : Fin (m' + 1) → ZMod p) (i₀ : Fin (m' + 1)) (hr : r i₀ ≠ 0),
            κ < 2 ∧
            let s₁ : ZMod p → Finset (Fin m' → ZMod p) := fun a =>
              univ.filter fun x' => hyperplaneEquiv r i₀ hr (a, x') ∈ B₁
            let s₂ : ZMod p → Finset (Fin m' → ZMod p) := fun c =>
              univ.filter fun y' => hyperplaneEquiv r i₀ hr (c, y') ∈ B₂
            let β₁s : ZMod p → ℝ := fun a => ((s₁ a).card : ℝ) / (p : ℝ) ^ m'
            let β₂s : ZMod p → ℝ := fun c => ((s₂ c).card : ℝ) / (p : ℝ) ^ m'
            let π : ℝ := ((B₁.card : ℝ) / (p : ℝ) ^ (m' + 1)) * ((B₂.card : ℝ) / (p : ℝ) ^ (m' + 1))
            (∑ a : ZMod p, ∑ c : ZMod p, Real.sqrt (β₁s a * β₂s c)) / (p : ℝ) ^ 2 ≤
              (1 - κ ^ 2 / 8) * Real.sqrt π := by
          have hchoose : ∃ r : Fin (m' + 1) → ZMod p, r ≠ 0 ∧
              (κ < ‖fourierHat p (m' + 1) (fun x => if x ∈ B₁ then (1 : ℂ) else 0) r‖ ∨
               κ < ‖fourierHat p (m' + 1) (fun x => if x ∈ B₂ then (1 : ℂ) else 0) r‖) := by
            by_cases hu1 : IsFourierUniform p (m' + 1) B₁ κ
            · have hu2 : ¬ IsFourierUniform p (m' + 1) B₂ κ := fun h2 => hreg ⟨hu1, h2⟩
              dsimp only [IsFourierUniform] at hu2
              push Not at hu2
              obtain ⟨r, hr, hbig⟩ := hu2
              exact ⟨r, hr, Or.inr hbig⟩
            · dsimp only [IsFourierUniform] at hu1
              push Not at hu1
              obtain ⟨r, hr, hbig⟩ := hu1
              exact ⟨r, hr, Or.inl hbig⟩
          obtain ⟨r, hr_ne, hbig⟩ := hchoose
          have hex_i : ∃ i₀ : Fin (m' + 1), r i₀ ≠ 0 := by
            by_contra hall; push Not at hall; exact hr_ne (funext hall)
          obtain ⟨i₀, hr⟩ := hex_i
          have hfact : ∀ (f₁ f₂ : ZMod p → ℝ), (∀ a, 0 ≤ f₁ a) → (∀ c, 0 ≤ f₂ c) →
              (∑ a : ZMod p, ∑ c : ZMod p, Real.sqrt (f₁ a * f₂ c)) / (p : ℝ) ^ 2 =
              ((∑ a : ZMod p, Real.sqrt (f₁ a)) / (p : ℝ)) *
              ((∑ c : ZMod p, Real.sqrt (f₂ c)) / (p : ℝ)) := by
            intro f₁ f₂ hf1 hf2
            rw [div_mul_div_comm, ← sq]
            congr 1
            rw [sum_mul]
            refine sum_congr rfl fun a _ => ?_
            rw [mul_sum]
            exact sum_congr rfl fun c _ => Real.sqrt_mul (hf1 a) (f₂ c)
          rcases hbig with hbig1 | hbig2
          · obtain ⟨hκ2, h1⟩ := avg_sqrt_slice_le_bhattacharyya p m' r i₀ hr hB₁ hκ_pos hbig1
            have h2 := (avg_sqrt_slice_le p m' r i₀ hr B₂).2
            refine ⟨r, i₀, hr, hκ2, ?_⟩
            dsimp only
            rw [hfact _ _ (fun _ => by positivity) (fun _ => by positivity),
              Real.sqrt_mul (by positivity)]
            have h1_nn : 0 ≤ (1 - κ ^ 2 / 8) * Real.sqrt ((B₁.card : ℝ) / (p : ℝ) ^ (m' + 1)) := by
              have hpos : 0 ≤ 1 - κ ^ 2 / 8 := by nlinarith
              positivity
            calc ((∑ a : ZMod p, Real.sqrt (((univ.filter fun x' =>
                    hyperplaneEquiv r i₀ hr (a, x') ∈ B₁).card : ℝ) / (p : ℝ) ^ m')) / (p : ℝ)) *
                  ((∑ c : ZMod p, Real.sqrt (((univ.filter fun y' =>
                    hyperplaneEquiv r i₀ hr (c, y') ∈ B₂).card : ℝ) / (p : ℝ) ^ m')) / (p : ℝ))
                ≤ ((1 - κ ^ 2 / 8) * Real.sqrt ((B₁.card : ℝ) / (p : ℝ) ^ (m' + 1))) *
                    Real.sqrt ((B₂.card : ℝ) / (p : ℝ) ^ (m' + 1)) :=
                  mul_le_mul h1 h2 (div_nonneg (sum_nonneg fun _ _ => Real.sqrt_nonneg _) hp_pos.le)
                    h1_nn
              _ = _ := by ring
          · obtain ⟨hκ2, h2⟩ := avg_sqrt_slice_le_bhattacharyya p m' r i₀ hr hB₂ hκ_pos hbig2
            have h1 := (avg_sqrt_slice_le p m' r i₀ hr B₁).2
            refine ⟨r, i₀, hr, hκ2, ?_⟩
            dsimp only
            rw [hfact _ _ (fun _ => by positivity) (fun _ => by positivity),
              Real.sqrt_mul (by positivity)]
            calc ((∑ a : ZMod p, Real.sqrt (((univ.filter fun x' =>
                    hyperplaneEquiv r i₀ hr (a, x') ∈ B₁).card : ℝ) / (p : ℝ) ^ m')) / (p : ℝ)) *
                  ((∑ c : ZMod p, Real.sqrt (((univ.filter fun y' =>
                    hyperplaneEquiv r i₀ hr (c, y') ∈ B₂).card : ℝ) / (p : ℝ) ^ m')) / (p : ℝ))
                ≤ Real.sqrt ((B₁.card : ℝ) / (p : ℝ) ^ (m' + 1)) *
                    ((1 - κ ^ 2 / 8) * Real.sqrt ((B₂.card : ℝ) / (p : ℝ) ^ (m' + 1))) :=
                  mul_le_mul h1 h2 (div_nonneg (sum_nonneg fun _ _ => Real.sqrt_nonneg _) hp_pos.le)
                    (Real.sqrt_nonneg _)
              _ = _ := by ring
        obtain ⟨r, i₀, hr, hκ2, hsqrt_sum⟩ := hex_slice
        dsimp only at hsqrt_sum
        let s₁ : ZMod p → Finset (Fin m' → ZMod p) := fun a =>
          univ.filter fun x' => hyperplaneEquiv r i₀ hr (a, x') ∈ B₁
        let s₂ : ZMod p → Finset (Fin m' → ZMod p) := fun c =>
          univ.filter fun y' => hyperplaneEquiv r i₀ hr (c, y') ∈ B₂
        let As : ZMod p → ZMod p → Finset ((Fin m' → ZMod p) × (Fin m' → ZMod p)) := fun a c =>
          univ.filter fun q =>
            (hyperplaneEquiv r i₀ hr (a, q.1), hyperplaneEquiv r i₀ hr (c, q.2)) ∈ A
        let β₁s : ZMod p → ℝ := fun a => ((s₁ a).card : ℝ) / (p : ℝ) ^ m'
        let β₂s : ZMod p → ℝ := fun c => ((s₂ c).card : ℝ) / (p : ℝ) ^ m'
        set β₁ : ℝ := (B₁.card : ℝ) / (p : ℝ) ^ (m' + 1)
        set β₂ : ℝ := (B₂.card : ℝ) / (p : ℝ) ^ (m' + 1)
        set π : ℝ := β₁ * β₂
        set α : ℝ := (A.card : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ))
        set Ω₀ : ℝ := (α - αs) * Real.sqrt π
        have hπ_pos : 0 < π := mul_pos (div_pos (Nat.cast_pos.mpr hB₁.card_pos) (by positivity))
          (div_pos (Nat.cast_pos.mpr hB₂.card_pos) (by positivity))
        have hΩ₀_pos : 0 < Ω₀ := mul_pos (by linarith) (Real.sqrt_pos.mpr hπ_pos)
        have h1sub_pos : 0 < 1 - κ ^ 2 / 8 := by nlinarith
        -- Exact partition counting for `A` across `(a, c)` slices
        have hA_sum : ∑ a : ZMod p, ∑ c : ZMod p, ((As a c).card : ℝ) = (A.card : ℝ) := by
          norm_cast
          have hbij : A.card = ((univ : Finset ((ZMod p × ZMod p) ×
              ((Fin m' → ZMod p) × (Fin m' → ZMod p)))).filter fun ⟨⟨a, c⟩, ⟨x', y'⟩⟩ =>
              (hyperplaneEquiv r i₀ hr (a, x'),
               hyperplaneEquiv r i₀ hr (c, y')) ∈ A).card := by
            refine Finset.card_bij (fun q _ =>
              let u := (hyperplaneEquiv r i₀ hr).symm q.1
              let v := (hyperplaneEquiv r i₀ hr).symm q.2
              ((u.1, v.1), (u.2, v.2)))
              ?_ ?_ ?_
            · intro q hq
              exact mem_filter.mpr ⟨mem_univ _, by
                simpa only [Prod.mk.eta, Equiv.apply_symm_apply] using hq⟩
            · intro q₁ _ q₂ _ h
              obtain ⟨hac, hxy⟩ := Prod.mk.inj h
              obtain ⟨ha, hc⟩ := Prod.mk.inj hac
              obtain ⟨hx, hy⟩ := Prod.mk.inj hxy
              exact Prod.ext ((hyperplaneEquiv r i₀ hr).symm.injective (Prod.ext ha hx))
                ((hyperplaneEquiv r i₀ hr).symm.injective (Prod.ext hc hy))
            · intro ⟨⟨a, c⟩, ⟨x', y'⟩⟩ hz
              refine ⟨(hyperplaneEquiv r i₀ hr (a, x'), hyperplaneEquiv r i₀ hr (c, y')),
                (mem_filter.mp hz).2, ?_⟩
              simp only [Equiv.symm_apply_apply]
          rw [hbij, card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
          exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by
            dsimp only [As]; rw [card_filter]
        have havg_s1 := (avg_sqrt_slice_le p m' r i₀ hr B₁).1
        have havg_s2 := (avg_sqrt_slice_le p m' r i₀ hr B₂).1
        have hsum_excess : ∑ a : ZMod p, ∑ c : ZMod p,
            (((As a c).card : ℝ) / ((p : ℝ) ^ m' * (p : ℝ) ^ m') - αs * (β₁s a * β₂s c)) =
            (p : ℝ) ^ 2 * Ω₀ * Real.sqrt π := by
          have hpull : ∑ a : ZMod p, ∑ c : ZMod p, αs * (β₁s a * β₂s c) =
              αs * ∑ a : ZMod p, ∑ c : ZMod p, β₁s a * β₂s c := by
            rw [mul_sum]
            exact sum_congr rfl fun a _ => (mul_sum _ _ _).symm
          have hsum_prod : ∑ a : ZMod p, ∑ c : ZMod p, β₁s a * β₂s c = (p : ℝ) ^ 2 * π := by
            have h1 : ∑ a : ZMod p, ∑ c : ZMod p, β₁s a * β₂s c =
                (∑ a : ZMod p, β₁s a) * (∑ c : ZMod p, β₂s c) := by
              rw [sum_mul]
              exact sum_congr rfl fun a _ => (mul_sum _ _ _).symm
            rw [h1, (div_eq_iff hp_pos.ne').mp havg_s1, (div_eq_iff hp_pos.ne').mp havg_s2]
            dsimp only [π]; ring
          simp_rw [sum_sub_distrib, ← sum_div]
          rw [hA_sum, hpull, hsum_prod]
          have hA_eq : (A.card : ℝ) = α * ((B₁.card : ℝ) * (B₂.card : ℝ)) :=
            (div_mul_cancel₀ _ (mul_ne_zero (Nat.cast_pos.mpr hB₁.card_pos).ne'
              (Nat.cast_pos.mpr hB₂.card_pos).ne')).symm
          have hπ_mul : (p : ℝ) ^ 2 * π =
              ((B₁.card : ℝ) * (B₂.card : ℝ)) / ((p : ℝ) ^ m' * (p : ℝ) ^ m') := by
            dsimp only [π, β₁, β₂]
            rw [pow_succ, div_mul_div_comm]
            generalize (B₁.card : ℝ) * (B₂.card : ℝ) = num
            field_simp [hp_pos.ne']
            rw [pow_succ]
            ring
          have hsqrt_sq : Real.sqrt π * Real.sqrt π = π := Real.mul_self_sqrt hπ_pos.le
          dsimp only [Ω₀]
          rw [mul_assoc, mul_assoc, hsqrt_sq, sub_mul, hA_eq, mul_div_assoc, ← hπ_mul]
          ring
        -- Pigeonhole over `(a, c)` with `0 < β₁s a * β₂s c`
        have hex_ac : ∃ a c : ZMod p, 0 < β₁s a * β₂s c ∧
            (Ω₀ / (1 - κ ^ 2 / 8)) * Real.sqrt (β₁s a * β₂s c) ≤
              ((As a c).card : ℝ) / ((p : ℝ) ^ m' * (p : ℝ) ^ m') - αs * (β₁s a * β₂s c) := by
          by_contra hnone
          push Not at hnone
          have hterm_le : ∀ a c : ZMod p,
              ((As a c).card : ℝ) / ((p : ℝ) ^ m' * (p : ℝ) ^ m') - αs * (β₁s a * β₂s c) ≤
              (Ω₀ / (1 - κ ^ 2 / 8)) * Real.sqrt (β₁s a * β₂s c) := by
            intro a c
            by_cases hpos : 0 < β₁s a * β₂s c
            · exact (hnone a c hpos).le
            · have hzero : β₁s a * β₂s c = 0 := le_antisymm (not_lt.mp hpos) (by positivity)
              have hA0 : As a c = ∅ := by
                rcases mul_eq_zero.mp hzero with h1 | h2
                · have hs1 : s₁ a = ∅ := card_eq_zero.mp (Nat.cast_eq_zero.mp
                    ((div_eq_zero_iff.mp h1).resolve_right (by positivity)))
                  ext ⟨x', y'⟩
                  simp only [As, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
                  intro hmem
                  have hx : x' ∈ s₁ a :=
                    mem_filter.mpr ⟨mem_univ _, (mem_product.mp (hsub hmem)).1⟩
                  rw [hs1] at hx; exact notMem_empty _ hx
                · have hs2 : s₂ c = ∅ := card_eq_zero.mp (Nat.cast_eq_zero.mp
                    ((div_eq_zero_iff.mp h2).resolve_right (by positivity)))
                  ext ⟨x', y'⟩
                  simp only [As, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
                  intro hmem
                  have hy : y' ∈ s₂ c :=
                    mem_filter.mpr ⟨mem_univ _, (mem_product.mp (hsub hmem)).2⟩
                  rw [hs2] at hy; exact notMem_empty _ hy
              rw [hA0, hzero, card_empty, Nat.cast_zero, zero_div, mul_zero, sub_zero,
                Real.sqrt_zero, mul_zero]
          have hsum_lt : ∑ a : ZMod p, ∑ c : ZMod p,
              (((As a c).card : ℝ) / ((p : ℝ) ^ m' * (p : ℝ) ^ m') - αs * (β₁s a * β₂s c)) ≤
              (Ω₀ / (1 - κ ^ 2 / 8)) * ∑ a : ZMod p, ∑ c : ZMod p, Real.sqrt (β₁s a * β₂s c) := by
            rw [mul_sum]
            refine sum_le_sum fun a _ => ?_
            rw [mul_sum]
            exact sum_le_sum fun c _ => hterm_le a c
          -- Strict inequality holds because at least one `(a, c)` has `0 < β₁s a * β₂s c`
          have hex_pos : ∃ a c : ZMod p, 0 < β₁s a * β₂s c := by
            by_contra hall0
            push Not at hall0
            have h0 : ∑ a : ZMod p, ∑ c : ZMod p, Real.sqrt (β₁s a * β₂s c) = 0 := by
              refine sum_eq_zero fun a _ => sum_eq_zero fun c _ => ?_
              have hz : β₁s a * β₂s c = 0 := le_antisymm (hall0 a c) (by positivity)
              rw [hz, Real.sqrt_zero]
            have hcontra : (p : ℝ) ^ 2 * Ω₀ * Real.sqrt π ≤ 0 := by
              rw [← hsum_excess]
              exact hsum_lt.trans (by rw [h0, mul_zero])
            have hpos_lhs : 0 < (p : ℝ) ^ 2 * Ω₀ * Real.sqrt π := by positivity
            linarith
          obtain ⟨a₀, c₀, hpos₀⟩ := hex_pos
          have hstrict : ∑ a : ZMod p, ∑ c : ZMod p,
              (((As a c).card : ℝ) / ((p : ℝ) ^ m' * (p : ℝ) ^ m') - αs * (β₁s a * β₂s c)) <
              (Ω₀ / (1 - κ ^ 2 / 8)) * ∑ a : ZMod p, ∑ c : ZMod p, Real.sqrt (β₁s a * β₂s c) := by
            rw [mul_sum]
            refine sum_lt_sum (fun a _ => ?_) ⟨a₀, mem_univ a₀, ?_⟩
            · rw [mul_sum]
              exact sum_le_sum fun c _ => hterm_le a c
            · rw [mul_sum]
              exact sum_lt_sum (fun c _ => hterm_le a₀ c) ⟨c₀, mem_univ c₀, hnone a₀ c₀ hpos₀⟩
          have hupper : (Ω₀ / (1 - κ ^ 2 / 8)) *
              ∑ a : ZMod p, ∑ c : ZMod p, Real.sqrt (β₁s a * β₂s c) ≤
              (p : ℝ) ^ 2 * Ω₀ * Real.sqrt π := by
            have h1 := (div_le_iff₀ (sq_pos_of_pos hp_pos)).mp hsqrt_sum
            have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg hΩ₀_pos.le h1sub_pos.le)
            have heq : (Ω₀ / (1 - κ ^ 2 / 8)) * ((1 - κ ^ 2 / 8) * Real.sqrt π * (p : ℝ) ^ 2) =
                (p : ℝ) ^ 2 * Ω₀ * Real.sqrt π := by
              have hcancel : (Ω₀ / (1 - κ ^ 2 / 8)) * (1 - κ ^ 2 / 8) = Ω₀ :=
                div_mul_cancel₀ Ω₀ h1sub_pos.ne'
              calc (Ω₀ / (1 - κ ^ 2 / 8)) * ((1 - κ ^ 2 / 8) * Real.sqrt π * (p : ℝ) ^ 2)
                  = ((Ω₀ / (1 - κ ^ 2 / 8)) * (1 - κ ^ 2 / 8)) * (Real.sqrt π * (p : ℝ) ^ 2) := by
                    ring
                _ = Ω₀ * (Real.sqrt π * (p : ℝ) ^ 2) := by rw [hcancel]
                _ = (p : ℝ) ^ 2 * Ω₀ * Real.sqrt π := by ring
            linarith
          rw [hsum_excess] at hstrict
          linarith
        obtain ⟨a, c, hπ1_pos, hslice_ge⟩ := hex_ac
        have hs1_ne : (s₁ a).Nonempty := by
          by_contra h0
          rw [not_nonempty_iff_eq_empty] at h0
          have hz : β₁s a = 0 := by dsimp only [β₁s]; rw [h0, card_empty, Nat.cast_zero, zero_div]
          rw [hz, zero_mul] at hπ1_pos
          exact lt_irrefl 0 hπ1_pos
        have hs2_ne : (s₂ c).Nonempty := by
          by_contra h0
          rw [not_nonempty_iff_eq_empty] at h0
          have hz : β₂s c = 0 := by dsimp only [β₂s]; rw [h0, card_empty, Nat.cast_zero, zero_div]
          rw [hz, mul_zero] at hπ1_pos
          exact lt_irrefl 0 hπ1_pos
        have hAs_sub : As a c ⊆ s₁ a ×ˢ s₂ c := fun q hq => by
          obtain ⟨h1, h2⟩ := mem_product.mp (hsub (mem_filter.mp hq).2)
          exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, mem_filter.mpr ⟨mem_univ _, h2⟩⟩
        have hAs_cf : IsCornerFree (As a c : Set ((Fin m' → ZMod p) × (Fin m' → ZMod p))) := by
          intro x₁ y₁ x₂ y₂ hc
          have h1 := (mem_filter.mp hc.fst_fst_mem).2
          have h2 := (mem_filter.mp hc.fst_snd_mem).2
          have h3 := (mem_filter.mp hc.snd_fst_mem).2
          have hadd : x₁ + y₂ = x₂ + y₁ := hc.add_eq_add
          let d' : Fin m' → ZMod p := x₂ - x₁
          have hy2 : y₂ = y₁ + d' := by
            dsimp only [d']
            have := congrArg (fun z => z - x₁) hadd
            rw [add_sub_cancel_left] at this
            rw [this]
            abel
          have hx2 : x₂ = x₁ + d' := by dsimp only [d']; abel
          rw [hx2, hyperplaneEquiv_add] at h3
          rw [hy2, hyperplaneEquiv_add] at h2
          have hd0 : hyperplaneEquiv r i₀ hr (0, d') = 0 := corner_shift_eq_zero hcf h1 h3 h2
          rw [← hyperplaneEquiv_zero r i₀ hr] at hd0
          have hd'0 : d' = 0 := congrArg Prod.snd ((hyperplaneEquiv r i₀ hr).injective hd0)
          exact (sub_eq_zero.mp hd'0).symm
        set π₁ : ℝ := β₁s a * β₂s c
        set α₁ : ℝ := ((As a c).card : ℝ) / (((s₁ a).card : ℝ) * ((s₂ c).card : ℝ))
        have hrew : ((As a c).card : ℝ) / ((p : ℝ) ^ m' * (p : ℝ) ^ m') - αs * π₁ =
            (α₁ - αs) * π₁ := by
          dsimp only [α₁, π₁, β₁s, β₂s]
          field_simp [(Nat.cast_pos.mpr hs1_ne.card_pos).ne',
            (Nat.cast_pos.mpr hs2_ne.card_pos).ne', hp_pos.ne']
        rw [hrew] at hslice_ge
        have hΩ1_ge : Ω₀ / (1 - κ ^ 2 / 8) ≤ (α₁ - αs) * Real.sqrt π₁ := by
          have hsq : Real.sqrt π₁ * Real.sqrt π₁ = π₁ := Real.mul_self_sqrt hπ1_pos.le
          have hmul : (Ω₀ / (1 - κ ^ 2 / 8)) * Real.sqrt π₁ ≤
              ((α₁ - αs) * Real.sqrt π₁) * Real.sqrt π₁ := by
            calc (Ω₀ / (1 - κ ^ 2 / 8)) * Real.sqrt π₁ ≤ (α₁ - αs) * π₁ := hslice_ge
              _ = ((α₁ - αs) * Real.sqrt π₁) * Real.sqrt π₁ := by
                  rw [mul_assoc, hsq]
          exact le_of_mul_le_mul_right hmul (Real.sqrt_pos.mpr hπ1_pos)
        have hα1_gt : αs < α₁ := by
          have hpos : 0 < (α₁ - αs) * Real.sqrt π₁ :=
            lt_of_lt_of_le (div_pos hΩ₀_pos h1sub_pos) hΩ1_ge
          have hsub : 0 < α₁ - αs := pos_of_mul_pos_left hpos (Real.sqrt_nonneg _)
          linarith
        obtain ⟨k', hk', B₁', B₂', A', hB₁', hB₂', hsub', hA'_ne, hcf',
            hu1', hu2', hα'_gt, hΩ'_sq⟩ :=
          ih (s₁ a) (s₂ c) hs1_ne hs2_ne (As a c) hAs_sub hAs_cf αs κ hαs_pos hκ_pos hα1_gt
        have hk_le : k' + 1 ≤ m' + 1 := Nat.succ_le_succ hk'
        refine ⟨k' + 1, hk_le, ?_⟩
        rw [Nat.succ_sub_succ]
        refine ⟨B₁', B₂', A', hB₁', hB₂', hsub', hA'_ne, hcf', hu1', hu2', hα'_gt, ?_⟩
        have hΩ1_sq : Ω₀ ^ 2 * (1 + κ ^ 2 / 8) ≤ ((α₁ - αs) * Real.sqrt π₁) ^ 2 := by
          have h1 : (Ω₀ / (1 - κ ^ 2 / 8)) ^ 2 ≤ ((α₁ - αs) * Real.sqrt π₁) ^ 2 :=
            pow_le_pow_left₀ (div_nonneg hΩ₀_pos.le h1sub_pos.le) hΩ1_ge 2
          have hu_bd : (1 - κ ^ 2 / 8) ^ 2 * (1 + κ ^ 2 / 8) ≤ 1 := by
            have hu_pos : 0 < κ ^ 2 / 8 := by positivity
            have hu_lt : κ ^ 2 / 8 < 1 / 2 := by nlinarith
            nlinarith [sq_nonneg (κ ^ 2 / 8)]
          have h2 : Ω₀ ^ 2 * (1 + κ ^ 2 / 8) ≤ (Ω₀ / (1 - κ ^ 2 / 8)) ^ 2 := by
            rw [div_pow, le_div_iff₀ (sq_pos_of_pos h1sub_pos)]
            have hmul := mul_le_mul_of_nonneg_left hu_bd (sq_nonneg Ω₀)
            linarith
          exact h2.trans h1
        calc Ω₀ ^ 2 * (1 + κ ^ 2 / 8) ^ (k' + 1)
            = (Ω₀ ^ 2 * (1 + κ ^ 2 / 8)) * (1 + κ ^ 2 / 8) ^ k' := by rw [pow_succ]; ring
          _ ≤ ((α₁ - αs) * Real.sqrt π₁) ^ 2 * (1 + κ ^ 2 / 8) ^ k' :=
              mul_le_mul_of_nonneg_right hΩ1_sq (by positivity)
          _ ≤ _ := hΩ'_sq

/-! ### Section 6: Outer iteration and all-prime explicit corners bounds -/

private lemma reciprocal_telescoping_step {α α' : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hα'_ge : α + (2 : ℝ) ^ (-12 : ℤ) * α ^ 2 ≤ α') :
    α'⁻¹ + (2 : ℝ) ^ (-13 : ℤ) ≤ α⁻¹ := by
  set b : ℝ := min α' (2 * α)
  have hb_ge : α + (2 : ℝ) ^ (-12 : ℤ) * α ^ 2 ≤ b := by
    refine le_min hα'_ge ?_
    have h1 : (2 : ℝ) ^ (-12 : ℤ) * α ^ 2 ≤ α := by
      have h12 : (2 : ℝ) ^ (-12 : ℤ) ≤ 1 := by norm_num
      have hsq : α ^ 2 ≤ α := by rw [sq]; exact mul_le_of_le_one_right hα_pos.le hα_le
      exact (mul_le_mul_of_nonneg_right h12 (sq_nonneg α)).trans (by linarith only [hsq])
    linarith only [h1]
  have hb_pos : 0 < b := lt_of_lt_of_le (by positivity) hb_ge
  have hb_le_α' : b ≤ α' := min_le_left _ _
  have hb_le_2α : b ≤ 2 * α := min_le_right _ _
  have hinv_le : α'⁻¹ ≤ b⁻¹ := inv_anti₀ hb_pos hb_le_α'
  have hdiff : (2 : ℝ) ^ (-13 : ℤ) ≤ α⁻¹ - b⁻¹ := by
    have heq : α⁻¹ - b⁻¹ = (b - α) / (α * b) := by field_simp [hα_pos.ne', hb_pos.ne']
    rw [heq, le_div_iff₀ (mul_pos hα_pos hb_pos)]
    have hnum : (2 : ℝ) ^ (-13 : ℤ) * 2 = (2 : ℝ) ^ (-12 : ℤ) := by norm_num
    have h1 : (2 : ℝ) ^ (-13 : ℤ) * (α * b) ≤ (2 : ℝ) ^ (-13 : ℤ) * (α * (2 * α)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb_le_2α hα_pos.le) (by positivity)
    have h2 : (2 : ℝ) ^ (-13 : ℤ) * (α * (2 * α)) = (2 : ℝ) ^ (-12 : ℤ) * α ^ 2 := by
      calc _ = ((2 : ℝ) ^ (-13 : ℤ) * 2) * α ^ 2 := by ring
        _ = _ := by rw [hnum]
    linarith only [h1, h2, hb_ge]
  linarith only [hinv_le, hdiff]

private lemma dim_loss_bound_of_regular {k : ℕ} {α₀ αs α' Ω₀ π π' : ℝ}
    (hα₀_pos : 0 < α₀) (hα₀_le : α₀ ≤ αs) (hαs_pos : 0 < αs) (hα'_gt : αs < α') (hα'_le1 : α' ≤ 1)
    (hπ_pos : 0 < π) (_hπ'_pos : 0 < π') (hπ'_le1 : π' ≤ 1) (hΩ₀_pos : 0 < Ω₀)
    (hΩ₀_sq : (2 : ℝ) ^ (-50 : ℤ) * α₀ ^ 10 * π ≤ Ω₀ ^ 2)
    (hΩ'_sq : Ω₀ ^ 2 * (1 + ((2 : ℝ) ^ (-24 : ℤ) * αs ^ 6 * Ω₀ ^ 3) ^ 2 / 8) ^ k ≤
      ((α' - αs) * Real.sqrt π') ^ 2) :
    (k : ℝ) < (2 : ℝ) ^ 251 * α₀ ^ (-52 : ℤ) * (π⁻¹) ^ 4 := by
  set κ : ℝ := (2 : ℝ) ^ (-24 : ℤ) * αs ^ 6 * Ω₀ ^ 3
  have hκ_pos : 0 < κ := by positivity
  have hΩ'_lt1 : ((α' - αs) * Real.sqrt π') ^ 2 < 1 := by
    have h1 : α' - αs < 1 := by linarith only [hα'_le1, hαs_pos]
    have h2 : 0 < α' - αs := by linarith only [hα'_gt]
    have h3 : Real.sqrt π' ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hπ'_le1
    have h4 : (α' - αs) * Real.sqrt π' < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right h2.le h3) h1
    have hnn : 0 ≤ (α' - αs) * Real.sqrt π' := mul_nonneg h2.le (Real.sqrt_nonneg π')
    simpa only [one_pow] using pow_lt_pow_left₀ h4 hnn (by decide : 2 ≠ 0)
  have hbern : 1 + (k : ℝ) * (κ ^ 2 / 8) ≤ (1 + κ ^ 2 / 8) ^ k :=
    one_add_mul_le_pow (by linarith only [show 0 ≤ κ ^ 2 / 8 by positivity]) k
  have hk_bound1 : (k : ℝ) * (Ω₀ ^ 2 * κ ^ 2) < 8 := by
    have h1 : Ω₀ ^ 2 * (1 + (k : ℝ) * (κ ^ 2 / 8)) < 1 :=
      (mul_le_mul_of_nonneg_left hbern (sq_nonneg Ω₀)).trans_lt (hΩ'_sq.trans_lt hΩ'_lt1)
    have hpos : 0 < Ω₀ ^ 2 := sq_pos_of_pos hΩ₀_pos
    linarith only [h1, hpos]
  have hden_ge : (2 : ℝ) ^ (-248 : ℤ) * α₀ ^ 52 * π ^ 4 ≤ Ω₀ ^ 2 * κ ^ 2 := by
    have hαs_ge_α0 : α₀ ^ 12 ≤ αs ^ 12 := pow_le_pow_left₀ hα₀_pos.le hα₀_le 12
    have hΩ_pow4 : ((2 : ℝ) ^ (-50 : ℤ) * α₀ ^ 10 * π) ^ 4 ≤ (Ω₀ ^ 2) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hΩ₀_sq 4
    have hsimp1 : Ω₀ ^ 2 * κ ^ 2 = (2 : ℝ) ^ (-48 : ℤ) * αs ^ 12 * (Ω₀ ^ 2) ^ 4 := by
      dsimp only [κ]
      have h24 : ((2 : ℝ) ^ (-24 : ℤ)) ^ 2 = (2 : ℝ) ^ (-48 : ℤ) := by norm_num
      calc Ω₀ ^ 2 * ((2 : ℝ) ^ (-24 : ℤ) * αs ^ 6 * Ω₀ ^ 3) ^ 2
          = ((2 : ℝ) ^ (-24 : ℤ)) ^ 2 * αs ^ 12 * (Ω₀ ^ 2) ^ 4 := by ring
        _ = _ := by rw [h24]
    have hsimp2 : (2 : ℝ) ^ (-48 : ℤ) * α₀ ^ 12 * ((2 : ℝ) ^ (-50 : ℤ) * α₀ ^ 10 * π) ^ 4 =
        (2 : ℝ) ^ (-248 : ℤ) * α₀ ^ 52 * π ^ 4 := by
      have hnum : (2 : ℝ) ^ (-48 : ℤ) * ((2 : ℝ) ^ (-50 : ℤ)) ^ 4 = (2 : ℝ) ^ (-248 : ℤ) := by
        norm_num
      calc _ = ((2 : ℝ) ^ (-48 : ℤ) * ((2 : ℝ) ^ (-50 : ℤ)) ^ 4) * α₀ ^ 52 * π ^ 4 := by ring
        _ = _ := by rw [hnum]
    rw [hsimp1, ← hsimp2]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hαs_ge_α0 (by positivity)) hΩ_pow4
      (by positivity) (by positivity)
  have hmul_lt : (k : ℝ) * ((2 : ℝ) ^ (-248 : ℤ) * α₀ ^ 52 * π ^ 4) < 8 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hden_ge (Nat.cast_nonneg k)) hk_bound1
  have hdiv := (lt_div_iff₀ (show 0 < (2 : ℝ) ^ (-248 : ℤ) * α₀ ^ 52 * π ^ 4 by positivity)).mpr
    hmul_lt
  have hrhs : 8 / ((2 : ℝ) ^ (-248 : ℤ) * α₀ ^ 52 * π ^ 4) =
      (2 : ℝ) ^ 251 * α₀ ^ (-52 : ℤ) * (π⁻¹) ^ 4 := by
    rw [zpow_neg α₀, show (52 : ℤ) = (52 : ℕ) from rfl, zpow_natCast, inv_pow]
    have h251 : (8 : ℝ) / (2 : ℝ) ^ (-248 : ℤ) = (2 : ℝ) ^ 251 := by norm_num
    field_simp [hα₀_pos.ne', hπ_pos.ne']
    linarith only [h251]
  linarith only [hdiv, hrhs]

private lemma outer_step_of_regular (p m : ℕ) [Fact p.Prime] [NeZero p]
    {B₁ B₂ : Finset (Fin m → ZMod p)} (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty)
    {A : Finset ((Fin m → ZMod p) × (Fin m → ZMod p))} (hsub : A ⊆ B₁ ×ˢ B₂) (hA : A.Nonempty)
    (hcf : IsCornerFree (A : Set ((Fin m → ZMod p) × (Fin m → ZMod p))))
    {α₀ : ℝ} (hα₀_pos : 0 < α₀)
    (hα_ge : α₀ ≤ (A.card : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ)))
    (hu₁ :
      let π : ℝ := ((B₁.card : ℝ) / (p : ℝ) ^ m) * ((B₂.card : ℝ) / (p : ℝ) ^ m)
      let α : ℝ := (A.card : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ))
      IsFourierUniform p m B₁ ((2 : ℝ) ^ (-24 : ℤ) * α ^ 6 * π * Real.sqrt π))
    (hu₂ :
      let π : ℝ := ((B₁.card : ℝ) / (p : ℝ) ^ m) * ((B₂.card : ℝ) / (p : ℝ) ^ m)
      let α : ℝ := (A.card : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ))
      IsFourierUniform p m B₂ ((2 : ℝ) ^ (-24 : ℤ) * α ^ 6 * π * Real.sqrt π))
    (hH1 :
      let π : ℝ := ((B₁.card : ℝ) / (p : ℝ) ^ m) * ((B₂.card : ℝ) / (p : ℝ) ^ m)
      let α : ℝ := (A.card : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ))
      8 ≤ α ^ 2 * π * (p : ℝ) ^ m) :
    let π : ℝ := ((B₁.card : ℝ) / (p : ℝ) ^ m) * ((B₂.card : ℝ) / (p : ℝ) ^ m)
    let α : ℝ := (A.card : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ))
    ∃ (k : ℕ) (_hk : k ≤ m) (B₁' B₂' : Finset (Fin (m - k) → ZMod p))
      (A' : Finset ((Fin (m - k) → ZMod p) × (Fin (m - k) → ZMod p))),
      B₁'.Nonempty ∧ B₂'.Nonempty ∧ A' ⊆ B₁' ×ˢ B₂' ∧ A'.Nonempty ∧
      IsCornerFree (A' : Set ((Fin (m - k) → ZMod p) × (Fin (m - k) → ZMod p))) ∧
      let π' : ℝ := ((B₁'.card : ℝ) / (p : ℝ) ^ (m - k)) * ((B₂'.card : ℝ) / (p : ℝ) ^ (m - k))
      let α' : ℝ := (A'.card : ℝ) / ((B₁'.card : ℝ) * (B₂'.card : ℝ))
      IsFourierUniform p (m - k) B₁' ((2 : ℝ) ^ (-24 : ℤ) * α' ^ 6 * π' * Real.sqrt π') ∧
      IsFourierUniform p (m - k) B₂' ((2 : ℝ) ^ (-24 : ℤ) * α' ^ 6 * π' * Real.sqrt π') ∧
      α ≤ α' ∧ α'⁻¹ + (2 : ℝ) ^ (-13 : ℤ) ≤ α⁻¹ ∧
      (2 : ℝ) ^ (-50 : ℤ) * α₀ ^ 10 * π ≤ π' ∧
      (k : ℝ) < (2 : ℝ) ^ 251 * α₀ ^ (-52 : ℤ) * (π⁻¹) ^ 4 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  intro π α
  dsimp only at hu₁ hu₂ hH1
  have hN_pos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr hp.pos) m
  have hα_pos : 0 < α := lt_of_lt_of_le hα₀_pos hα_ge
  have hα_le : α ≤ 1 := by
    refine (div_le_one (mul_pos (Nat.cast_pos.mpr hB₁.card_pos)
      (Nat.cast_pos.mpr hB₂.card_pos))).mpr ?_
    have hle := card_le_card hsub; rw [card_product] at hle; exact_mod_cast hle
  have hπ_pos : 0 < π := mul_pos (div_pos (Nat.cast_pos.mpr hB₁.card_pos) hN_pos)
    (div_pos (Nat.cast_pos.mpr hB₂.card_pos) hN_pos)
  have hH1' : 8 ≤ α ^ 2 * ((B₁.card : ℝ) / (p : ℝ) ^ m) * ((B₂.card : ℝ) / (p : ℝ) ^ m) *
      (p : ℝ) ^ m := by
    linarith
  obtain ⟨B1t, B2t, hB1t_sub, hB2t_sub, hB1t_ne, hB2t_ne, hαt_ge, hr₁, hr₂⟩ :=
    exists_subrect_sq_increment_of_isCornerFree p m hB₁ hB₂ hsub hA hcf (by positivity) hu₁ hu₂
      hH1' le_rfl
  set At : Finset ((Fin m → ZMod p) × (Fin m → ZMod p)) :=
    A.filter fun q => q.1 ∈ B1t ∧ q.2 ∈ B2t
  have hAt_sub : At ⊆ B1t ×ˢ B2t := fun q hq => mem_product.mpr (mem_filter.mp hq).2
  have hAt_cf : IsCornerFree (At : Set ((Fin m → ZMod p) × (Fin m → ZMod p))) :=
    hcf.mono (Finset.coe_subset.mpr (filter_subset _ _))
  set αt : ℝ := (At.card : ℝ) / ((B1t.card : ℝ) * (B2t.card : ℝ))
  set πt : ℝ := ((B1t.card : ℝ) / (p : ℝ) ^ m) * ((B2t.card : ℝ) / (p : ℝ) ^ m)
  have hπt_ge : (2 : ℝ) ^ (-26 : ℤ) * α ^ 6 * π ≤ πt := by
    have h1 := (le_div_iff₀ (Nat.cast_pos.mpr hB₁.card_pos)).mp hr₁
    have h2 := (le_div_iff₀ (Nat.cast_pos.mpr hB₂.card_pos)).mp hr₂
    have hmul := mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg _)
    have hnum : (1 / 2 : ℝ) * (2 : ℝ) ^ (-25 : ℤ) = (2 : ℝ) ^ (-26 : ℤ) := by norm_num
    dsimp only [πt, π]
    rw [div_mul_div_comm, div_mul_div_comm, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (mul_nonneg hN_pos.le hN_pos.le)
    calc (2 : ℝ) ^ (-26 : ℤ) * α ^ 6 * ((B₁.card : ℝ) * (B₂.card : ℝ))
        = ((1 / 2 : ℝ) * α * (B₁.card : ℝ)) * ((2 : ℝ) ^ (-25 : ℤ) * α ^ 5 * (B₂.card : ℝ)) := by
          rw [← hnum]; ring
      _ ≤ (B1t.card : ℝ) * (B2t.card : ℝ) := hmul
  set αs : ℝ := α + (2 : ℝ) ^ (-12 : ℤ) * α ^ 2
  have hαs_pos : 0 < αs := by positivity
  have hαt_ge' : α + (2 : ℝ) ^ (-11 : ℤ) * α ^ 2 ≤ αt := hαt_ge
  have hdiff_ge : (2 : ℝ) ^ (-12 : ℤ) * α ^ 2 ≤ αt - αs := by
    have hnum : (2 : ℝ) ^ (-11 : ℤ) - (2 : ℝ) ^ (-12 : ℤ) = (2 : ℝ) ^ (-12 : ℤ) := by norm_num
    dsimp only [αs]
    nlinarith
  have hαs_lt : αs < αt := by
    have : (0 : ℝ) < (2 : ℝ) ^ (-12 : ℤ) * α ^ 2 := by positivity
    linarith
  set Ω₀ : ℝ := (αt - αs) * Real.sqrt πt
  have hΩ₀_ge : (2 : ℝ) ^ (-25 : ℤ) * α ^ 5 * Real.sqrt π ≤ Ω₀ := by
    have hsqrt_πt : (2 : ℝ) ^ (-13 : ℤ) * α ^ 3 * Real.sqrt π ≤ Real.sqrt πt := by
      have h1 := Real.sqrt_le_sqrt hπt_ge
      have h2 : Real.sqrt ((2 : ℝ) ^ (-26 : ℤ) * α ^ 6 * π) =
          (2 : ℝ) ^ (-13 : ℤ) * α ^ 3 * Real.sqrt π := by
        have hsq : (2 : ℝ) ^ (-26 : ℤ) * α ^ 6 = ((2 : ℝ) ^ (-13 : ℤ) * α ^ 3) ^ 2 := by
          norm_num; ring
        rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      rwa [h2] at h1
    have hmul := mul_le_mul hdiff_ge hsqrt_πt (by positivity) (by linarith)
    have hnum : (2 : ℝ) ^ (-12 : ℤ) * (2 : ℝ) ^ (-13 : ℤ) = (2 : ℝ) ^ (-25 : ℤ) := by norm_num
    calc (2 : ℝ) ^ (-25 : ℤ) * α ^ 5 * Real.sqrt π
        = ((2 : ℝ) ^ (-12 : ℤ) * α ^ 2) * ((2 : ℝ) ^ (-13 : ℤ) * α ^ 3 * Real.sqrt π) := by
          rw [← hnum]; ring
      _ ≤ Ω₀ := hmul
  have hΩ₀_sq : (2 : ℝ) ^ (-50 : ℤ) * α₀ ^ 10 * π ≤ Ω₀ ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hΩ₀_ge 2
    have hsq : ((2 : ℝ) ^ (-25 : ℤ) * α ^ 5 * Real.sqrt π) ^ 2 =
        (2 : ℝ) ^ (-50 : ℤ) * α ^ 10 * π := by
      have h50 : ((2 : ℝ) ^ (-25 : ℤ)) ^ 2 = (2 : ℝ) ^ (-50 : ℤ) := by norm_num
      rw [mul_pow, mul_pow, Real.sq_sqrt hπ_pos.le, h50]
      ring
    have hα10 : α₀ ^ 10 ≤ α ^ 10 := pow_le_pow_left₀ hα₀_pos.le hα_ge 10
    have h2 : (2 : ℝ) ^ (-50 : ℤ) * α₀ ^ 10 * π ≤ (2 : ℝ) ^ (-50 : ℤ) * α ^ 10 * π :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα10 (by positivity)) hπ_pos.le
    linarith
  have hΩ₀_pos : 0 < Ω₀ := lt_of_lt_of_le (by positivity) hΩ₀_ge
  set κ : ℝ := (2 : ℝ) ^ (-24 : ℤ) * αs ^ 6 * Ω₀ ^ 3
  have hκ_pos : 0 < κ := by positivity
  obtain ⟨k, hk, B₁', B₂', A', hB₁', hB₂', hsub', hA'_ne, hcf', hu1', hu2', hα'_gt, hΩ'_sq⟩ :=
    exists_regular_subspace_of_isCornerFree p m B1t B2t hB1t_ne hB2t_ne At hAt_sub hAt_cf αs κ
      hαs_pos hκ_pos hαs_lt
  change Ω₀ ^ 2 * (1 + κ ^ 2 / 8) ^ k ≤
    (((A'.card : ℝ) / ((B₁'.card : ℝ) * (B₂'.card : ℝ)) - αs) *
      Real.sqrt (((B₁'.card : ℝ) / (p : ℝ) ^ (m - k)) * ((B₂'.card : ℝ) / (p : ℝ) ^ (m - k)))) ^ 2
    at hΩ'_sq
  clear_value αt πt Ω₀
  have hN'_pos : (0 : ℝ) < (p : ℝ) ^ (m - k) := pow_pos (Nat.cast_pos.mpr hp.pos) (m - k)
  set π' : ℝ := ((B₁'.card : ℝ) / (p : ℝ) ^ (m - k)) * ((B₂'.card : ℝ) / (p : ℝ) ^ (m - k))
  set α' : ℝ := (A'.card : ℝ) / ((B₁'.card : ℝ) * (B₂'.card : ℝ))
  have hα'_le1 : α' ≤ 1 := by
    refine (div_le_one (mul_pos (Nat.cast_pos.mpr hB₁'.card_pos)
      (Nat.cast_pos.mpr hB₂'.card_pos))).mpr ?_
    have hle := card_le_card hsub'; rw [card_product] at hle; exact_mod_cast hle
  have hπ'_le1 : π' ≤ 1 := by
    have h1 : (B₁'.card : ℝ) / (p : ℝ) ^ (m - k) ≤ 1 := by
      refine (div_le_one hN'_pos).mpr ?_
      rw [← card_vec_zmod p (m - k)]
      exact Nat.cast_le.mpr (card_le_univ B₁')
    have h2 : (B₂'.card : ℝ) / (p : ℝ) ^ (m - k) ≤ 1 := by
      refine (div_le_one hN'_pos).mpr ?_
      rw [← card_vec_zmod p (m - k)]
      exact Nat.cast_le.mpr (card_le_univ B₂')
    have h2nn : 0 ≤ (B₂'.card : ℝ) / (p : ℝ) ^ (m - k) := div_nonneg (Nat.cast_nonneg _) hN'_pos.le
    nlinarith
  have hπ'_pos : 0 < π' := mul_pos (div_pos (Nat.cast_pos.mpr hB₁'.card_pos) hN'_pos)
    (div_pos (Nat.cast_pos.mpr hB₂'.card_pos) hN'_pos)
  have hΩ'_ge : Ω₀ ^ 2 ≤ ((α' - αs) * Real.sqrt π') ^ 2 := by
    have hpow : 1 ≤ (1 + κ ^ 2 / 8) ^ k :=
      one_le_pow₀ (by linarith [show 0 ≤ κ ^ 2 / 8 by positivity])
    exact (le_mul_of_one_le_right (sq_nonneg Ω₀) hpow).trans hΩ'_sq
  have hπ'_ge_Ω0 : Ω₀ ^ 2 ≤ π' := by
    have hdiff_nn : 0 ≤ α' - αs := by linarith only [hα'_gt]
    have hdiff_le1 : α' - αs ≤ 1 := by linarith only [hα'_le1, hαs_pos]
    have hdiff_sq : (α' - αs) ^ 2 ≤ 1 := pow_le_one₀ hdiff_nn hdiff_le1
    calc Ω₀ ^ 2 ≤ ((α' - αs) * Real.sqrt π') ^ 2 := hΩ'_ge
      _ = (α' - αs) ^ 2 * π' := by rw [mul_pow, Real.sq_sqrt hπ'_pos.le]
      _ ≤ 1 * π' := mul_le_mul_of_nonneg_right hdiff_sq hπ'_pos.le
      _ = π' := one_mul π'
  have hκ_le_req : κ ≤ (2 : ℝ) ^ (-24 : ℤ) * α' ^ 6 * π' * Real.sqrt π' := by
    have hαs_le_α' : αs ^ 6 ≤ α' ^ 6 := pow_le_pow_left₀ hαs_pos.le hα'_gt.le 6
    have hΩ0_le_sqrt : Ω₀ ≤ Real.sqrt π' := by
      simpa only [Real.sqrt_sq hΩ₀_pos.le] using Real.sqrt_le_sqrt hπ'_ge_Ω0
    have hΩ3 : Ω₀ ^ 3 ≤ π' * Real.sqrt π' := by
      calc Ω₀ ^ 3 = Ω₀ ^ 2 * Ω₀ := by ring
        _ ≤ π' * Real.sqrt π' := mul_le_mul hπ'_ge_Ω0 hΩ0_le_sqrt hΩ₀_pos.le hπ'_pos.le
    have hα'_pos : 0 < α' := hαs_pos.trans hα'_gt
    dsimp only [κ]
    calc (2 : ℝ) ^ (-24 : ℤ) * αs ^ 6 * Ω₀ ^ 3
        ≤ (2 : ℝ) ^ (-24 : ℤ) * α' ^ 6 * (π' * Real.sqrt π') :=
          mul_le_mul (mul_le_mul_of_nonneg_left hαs_le_α' (by norm_num)) hΩ3
            (pow_nonneg hΩ₀_pos.le 3) (mul_nonneg (by norm_num) (pow_nonneg hα'_pos.le 6))
      _ = _ := by ring
  have htele : α'⁻¹ + (2 : ℝ) ^ (-13 : ℤ) ≤ α⁻¹ :=
    reciprocal_telescoping_step hα_pos hα_le (by dsimp only [αs] at hα'_gt; linarith only [hα'_gt])
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (-12 : ℤ) * α ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hα_pos)
  have hk_lt : (k : ℝ) < (2 : ℝ) ^ 251 * α₀ ^ (-52 : ℤ) * (π⁻¹) ^ 4 :=
    dim_loss_bound_of_regular hα₀_pos
      (by dsimp only [αs]; linarith only [hα_ge, hpos2])
      hαs_pos hα'_gt hα'_le1 hπ_pos hπ'_pos hπ'_le1 hΩ₀_pos hΩ₀_sq hΩ'_sq
  refine ⟨k, hk, B₁', B₂', A', hB₁', hB₂', hsub', hA'_ne, hcf',
    fun r hr => (hu1' r hr).trans hκ_le_req,
    fun r hr => (hu2' r hr).trans hκ_le_req,
    ?_, htele, hΩ₀_sq.trans hπ'_ge_Ω0, hk_lt⟩
  change α ≤ α'
  linarith only [hα'_gt, hpos2]

/-- All-prime explicit corners threshold on `𝔽_pⁿ × 𝔽_pⁿ` (generalizing the `p = 2`
Lacey–McClain regime uniformly to every prime `p ≥ 2` with explicit constant `2²¹`): for every
`n ≥ 1`, every `α₀ ∈ (0, 1 / 2]`, and every corner-free `A` with density at least `α₀`,
`log₂ n < 2²¹ · α₀⁻¹ · log₂ (1 / α₀)`. -/
theorem logb_lt_laceyMcClain_of_isCornerFree (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n)
    {α₀ : ℝ} (hα₀_pos : 0 < α₀) (hα₀_le : α₀ ≤ 1 / 2)
    {A : Finset ((Fin n → ZMod p) × (Fin n → ZMod p))}
    (hcf : IsCornerFree (A : Set ((Fin n → ZMod p) × (Fin n → ZMod p))))
    (hdens : α₀ * (p : ℝ) ^ (2 * n) ≤ (A.card : ℝ)) :
    Real.logb 2 n < (2 : ℝ) ^ 21 * α₀⁻¹ * Real.logb 2 (1 / α₀) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  set cstep : ℝ := (2 : ℝ) ^ (-50 : ℤ) * α₀ ^ 10
  have hcstep_pos : 0 < cstep := by positivity
  have hcstep_lt1 : cstep < 1 := by
    have h1 : α₀ ^ 10 ≤ 1 := pow_le_one₀ hα₀_pos.le (by linarith)
    have h2 : (2 : ℝ) ^ (-50 : ℤ) < 1 := by norm_num
    have h3 : (0 : ℝ) < (2 : ℝ) ^ (-50 : ℤ) := by norm_num
    nlinarith [pow_nonneg hα₀_pos.le 10]
  let P : ℕ → ℝ := fun t => (cstep⁻¹) ^ t
  have hP_ge1 : ∀ t, 1 ≤ P t := fun t =>
    one_le_pow₀ ((one_le_inv₀ hcstep_pos).mpr hcstep_lt1.le)
  have hP_mono : ∀ t, P t ≤ P (t + 1) := fun t => by
    dsimp only [P]
    rw [pow_succ]
    have h1 : 1 ≤ cstep⁻¹ := (one_le_inv₀ hcstep_pos).mpr hcstep_lt1.le
    nlinarith [pow_nonneg (inv_pos.mpr hcstep_pos).le t]
  -- Iteration state predicate at step `t`
  let ValidState (t : ℕ) (m : ℕ) : Prop :=
    m ≤ n ∧
    ∃ (B₁ B₂ : Finset (Fin m → ZMod p))
      (At : Finset ((Fin m → ZMod p) × (Fin m → ZMod p))),
      B₁.Nonempty ∧ B₂.Nonempty ∧ At ⊆ B₁ ×ˢ B₂ ∧ At.Nonempty ∧
      IsCornerFree (At : Set ((Fin m → ZMod p) × (Fin m → ZMod p))) ∧
      let π : ℝ := ((B₁.card : ℝ) / (p : ℝ) ^ m) * ((B₂.card : ℝ) / (p : ℝ) ^ m)
      let α : ℝ := (At.card : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ))
      IsFourierUniform p m B₁ ((2 : ℝ) ^ (-24 : ℤ) * α ^ 6 * π * Real.sqrt π) ∧
      IsFourierUniform p m B₂ ((2 : ℝ) ^ (-24 : ℤ) * α ^ 6 * π * Real.sqrt π) ∧
      α₀ ≤ α ∧ α⁻¹ + (t : ℝ) * (2 : ℝ) ^ (-13 : ℤ) ≤ α₀⁻¹ ∧
      cstep ^ t ≤ π ∧
      ((n - m : ℕ) : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ 251 * α₀ ^ (-52 : ℤ) * (P t) ^ 4
  let StoppedAt (T : ℕ) : Prop :=
    ∃ m : ℕ, m ≤ n ∧
    ∃ (B₁ B₂ : Finset (Fin m → ZMod p))
      (At : Finset ((Fin m → ZMod p) × (Fin m → ZMod p))),
      B₁.Nonempty ∧ B₂.Nonempty ∧ At ⊆ B₁ ×ˢ B₂ ∧ At.Nonempty ∧
      let π : ℝ := ((B₁.card : ℝ) / (p : ℝ) ^ m) * ((B₂.card : ℝ) / (p : ℝ) ^ m)
      let α : ℝ := (At.card : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ))
      α₀ ≤ α ∧ α⁻¹ + (T : ℝ) * (2 : ℝ) ^ (-13 : ℤ) ≤ α₀⁻¹ ∧
      cstep ^ T ≤ π ∧
      ((n - m : ℕ) : ℝ) ≤ (T : ℝ) * (2 : ℝ) ^ 251 * α₀ ^ (-52 : ℤ) * (P T) ^ 4 ∧
      α ^ 2 * π * (p : ℝ) ^ m < 8
  -- Step 0 is valid
  have hinit : ValidState 0 n := by
    have hA_ne : A.Nonempty := by
      have hpos : (0 : ℝ) < (A.card : ℝ) := lt_of_lt_of_le (by positivity) hdens
      exact card_pos.mp (Nat.cast_pos.mp hpos)
    refine ⟨le_rfl, univ, univ, A, univ_nonempty, univ_nonempty, subset_univ _, hA_ne, hcf, ?_⟩
    have hcard_u : ((univ : Finset (Fin n → ZMod p)).card : ℝ) = (p : ℝ) ^ n := by
      rw [card_univ]; exact card_vec_zmod p n
    have hπ0 : (((univ : Finset (Fin n → ZMod p)).card : ℝ) / (p : ℝ) ^ n) *
        (((univ : Finset (Fin n → ZMod p)).card : ℝ) / (p : ℝ) ^ n) = 1 := by
      rw [hcard_u, div_self (by positivity), one_mul]
    have hα0_le : α₀ ≤ (A.card : ℝ) /
        (((univ : Finset (Fin n → ZMod p)).card : ℝ) *
          ((univ : Finset (Fin n → ZMod p)).card : ℝ)) := by
      rw [hcard_u, ← pow_add, ← two_mul]
      exact (le_div_iff₀ (by positivity)).mpr hdens
    have hu_univ : ∀ η : ℝ, 0 ≤ η → IsFourierUniform p n (univ : Finset (Fin n → ZMod p)) η := by
      intro η hη r hr
      have h0 : fourierHat p n
          (fun x => if x ∈ (univ : Finset (Fin n → ZMod p)) then (1 : ℂ) else 0) r = 0 := by
        dsimp only [fourierHat]
        simp_rw [mem_univ, ite_true, one_mul, ← vecChar_neg_left, sum_vecChar_right,
          ite_eq_right (neg_ne_zero.mpr hr), mul_zero]
      rw [h0, norm_zero]
      exact hη
    refine ⟨hu_univ _ (by positivity), hu_univ _ (by positivity), hα0_le, ?_, ?_, ?_⟩
    · simp only [Nat.cast_zero, zero_mul, add_zero]
      exact inv_anti₀ hα₀_pos hα0_le
    · rw [pow_zero, hπ0]
    · simp only [Nat.sub_self, Nat.cast_zero, zero_mul, le_refl]
  -- Induction: for every `t`, either stopped by `T ≤ t` or active at `t`
  have hloop : ∀ t : ℕ, (∃ T ≤ t, StoppedAt T) ∨ (∃ m, ValidState t m) := by
    intro t
    induction t with
    | zero => exact Or.inr ⟨n, hinit⟩
    | succ t ih =>
        rcases ih with ⟨T, hTt, hstop⟩ | ⟨m, hm_le, B₁, B₂, At, hB₁, hB₂, hsub, hAt_ne, hcf_t,
            hu₁, hu₂, hα_ge, htele, hπ_ge, hloss⟩
        · exact Or.inl ⟨T, Nat.le_succ_of_le hTt, hstop⟩
        · set π : ℝ := ((B₁.card : ℝ) / (p : ℝ) ^ m) * ((B₂.card : ℝ) / (p : ℝ) ^ m)
          set α : ℝ := (At.card : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ))
          by_cases hH1 : 8 ≤ α ^ 2 * π * (p : ℝ) ^ m
          · obtain ⟨k, hk, B₁', B₂', A', hB₁', hB₂', hsub', hA'_ne, hcf', hu₁', hu₂', hα_le',
                htele', hπ', hk_lt⟩ :=
              outer_step_of_regular p m hB₁ hB₂ hsub hAt_ne hcf_t hα₀_pos hα_ge hu₁ hu₂ hH1
            refine Or.inr ⟨m - k, by omega, B₁', B₂', A', hB₁', hB₂', hsub', hA'_ne, hcf',
              hu₁', hu₂', hα_ge.trans hα_le', ?_, ?_, ?_⟩
            · push_cast; linarith
            · rw [pow_succ']
              exact (mul_le_mul_of_nonneg_left hπ_ge hcstep_pos.le).trans hπ'
            · have hπ_inv : π⁻¹ ≤ P t := by
                dsimp only [P]
                rw [inv_pow]
                exact inv_anti₀ (pow_pos hcstep_pos t) hπ_ge
              have hP_le : (P t) ^ 4 ≤ (P (t + 1)) ^ 4 :=
                pow_le_pow_left₀ (by positivity) (hP_mono t) 4
              have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ 251 * α₀ ^ (-52 : ℤ) * (P (t + 1)) ^ 4 := by
                have h1 : (π⁻¹) ^ 4 ≤ (P t) ^ 4 := pow_le_pow_left₀ (by positivity) hπ_inv 4
                have h2 : (π⁻¹) ^ 4 ≤ (P (t + 1)) ^ 4 := h1.trans hP_le
                exact hk_lt.le.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
              have hloss_up : ((n - m : ℕ) : ℝ) ≤
                  (t : ℝ) * (2 : ℝ) ^ 251 * α₀ ^ (-52 : ℤ) * (P (t + 1)) ^ 4 :=
                hloss.trans (mul_le_mul_of_nonneg_left hP_le (by positivity))
              have hnat : n - (m - k) = (n - m) + k := by omega
              rw [hnat, Nat.cast_add, Nat.cast_succ]
              nlinarith
          · push Not at hH1
            exact Or.inl ⟨t, Nat.le_succ t, m, hm_le, B₁, B₂, At, hB₁, hB₂, hsub, hAt_ne,
              hα_ge, htele, hπ_ge, hloss, hH1⟩
  -- At `t_max = ⌊2¹³ α₀⁻¹⌋ + 1`, the active branch is impossible
  set tmax : ℕ := Nat.floor ((2 : ℝ) ^ 13 * α₀⁻¹) + 1
  have hstop_ex : ∃ T : ℕ, StoppedAt T := by
    rcases hloop tmax with ⟨T, _, hstop⟩ | ⟨m, _, B₁, B₂, At, hB₁, hB₂, hsub, _, _, _, _,
        hα_ge, htele, _, _⟩
    · exact ⟨T, hstop⟩
    · exfalso
      set α : ℝ := (At.card : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ))
      have hα_pos : 0 < α := lt_of_lt_of_le hα₀_pos hα_ge
      have hα_le1 : α ≤ 1 := by
        refine (div_le_one (mul_pos (Nat.cast_pos.mpr hB₁.card_pos)
          (Nat.cast_pos.mpr hB₂.card_pos))).mpr ?_
        have hle := card_le_card hsub; rw [card_product] at hle; exact_mod_cast hle
      have hα_inv_ge1 : 1 ≤ α⁻¹ := (one_le_inv₀ hα_pos).mpr hα_le1
      have htmax_gt : (2 : ℝ) ^ 13 * α₀⁻¹ < (tmax : ℝ) := by
        dsimp only [tmax]; push_cast; exact Nat.lt_floor_add_one _
      have hprod_gt : α₀⁻¹ < (tmax : ℝ) * (2 : ℝ) ^ (-13 : ℤ) := by
        have hnum : (2 : ℝ) ^ 13 * (2 : ℝ) ^ (-13 : ℤ) = 1 := by norm_num
        have hmul := mul_lt_mul_of_pos_right htmax_gt
          (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-13 : ℤ))
        calc α₀⁻¹ = ((2 : ℝ) ^ 13 * (2 : ℝ) ^ (-13 : ℤ)) * α₀⁻¹ := by rw [hnum, one_mul]
          _ = (2 : ℝ) ^ 13 * α₀⁻¹ * (2 : ℝ) ^ (-13 : ℤ) := by ring
          _ < (tmax : ℝ) * (2 : ℝ) ^ (-13 : ℤ) := hmul
      linarith
  obtain ⟨T, m, hm_le, B₁, B₂, At, hB₁, hB₂, hsub, _, hα_ge, htele, hπ_ge, hloss, hsmall⟩ :=
    hstop_ex
  set π : ℝ := ((B₁.card : ℝ) / (p : ℝ) ^ m) * ((B₂.card : ℝ) / (p : ℝ) ^ m)
  set α : ℝ := (At.card : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ))
  have hα_pos : 0 < α := lt_of_lt_of_le hα₀_pos hα_ge
  have hα_le1 : α ≤ 1 := by
    refine (div_le_one (mul_pos (Nat.cast_pos.mpr hB₁.card_pos)
      (Nat.cast_pos.mpr hB₂.card_pos))).mpr ?_
    have hle := card_le_card hsub; rw [card_product] at hle; exact_mod_cast hle
  have hT_lt : (T : ℝ) < (2 : ℝ) ^ 13 * α₀⁻¹ := by
    have hα_inv_ge1 : 1 ≤ α⁻¹ := (one_le_inv₀ hα_pos).mpr hα_le1
    have h1 : (T : ℝ) * (2 : ℝ) ^ (-13 : ℤ) < α₀⁻¹ := by linarith
    have hmul := mul_lt_mul_of_pos_right h1 (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 13)
    have hnum : (2 : ℝ) ^ (-13 : ℤ) * (2 : ℝ) ^ 13 = 1 := by norm_num
    calc (T : ℝ) = (T : ℝ) * ((2 : ℝ) ^ (-13 : ℤ) * (2 : ℝ) ^ 13) := by rw [hnum, mul_one]
      _ = (T : ℝ) * (2 : ℝ) ^ (-13 : ℤ) * (2 : ℝ) ^ 13 := by ring
      _ < α₀⁻¹ * (2 : ℝ) ^ 13 := hmul
      _ = (2 : ℝ) ^ 13 * α₀⁻¹ := by ring
  have hα₀_inv_ge2 : 2 ≤ α₀⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hα₀_pos]
    norm_num
    exact hα₀_le
  have hm_lt : (m : ℝ) < (2 : ℝ) ^ 264 * α₀ ^ (-53 : ℤ) * (P T) ^ 4 := by
    have h2m_lt : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
    have h2m_le_pm : (2 : ℝ) ^ m ≤ (p : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) hp2 m
    have hpm_lt : (p : ℝ) ^ m < 8 * (α₀⁻¹) ^ 2 * P T := by
      have hden_ge : α₀ ^ 2 * cstep ^ T ≤ α ^ 2 * π :=
        mul_le_mul (pow_le_pow_left₀ hα₀_pos.le hα_ge 2) hπ_ge (by positivity) (sq_nonneg α)
      have h1 : α₀ ^ 2 * cstep ^ T * (p : ℝ) ^ m < 8 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hden_ge (by positivity)) hsmall
      have hdiv := (lt_div_iff₀ (show 0 < α₀ ^ 2 * cstep ^ T by positivity)).mpr
        (by rw [mul_comm]; exact h1)
      have heq : 8 / (α₀ ^ 2 * cstep ^ T) = 8 * (α₀⁻¹) ^ 2 * P T := by
        dsimp only [P]
        rw [inv_pow, inv_pow]
        field_simp [hα₀_pos.ne', hcstep_pos.ne']
      linarith
    have hPT_ge1 : 1 ≤ P T := hP_ge1 T
    have hPT_le4 : P T ≤ (P T) ^ 4 := by
      have h1 : (P T) ^ 1 ≤ (P T) ^ 4 := pow_le_pow_right₀ hPT_ge1 (by decide)
      simpa only [pow_one] using h1
    have hα_le53 : (α₀⁻¹) ^ 2 ≤ α₀ ^ (-53 : ℤ) := by
      rw [zpow_neg, show (53 : ℤ) = (53 : ℕ) from rfl, zpow_natCast, ← inv_pow]
      exact pow_le_pow_right₀ (by linarith) (by decide)
    have h8_le : (8 : ℝ) ≤ (2 : ℝ) ^ 264 := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (2 : ℝ) ^ 264 := pow_le_pow_right₀ (by norm_num) (by decide)
    have hbig : 8 * (α₀⁻¹) ^ 2 * P T ≤ (2 : ℝ) ^ 264 * α₀ ^ (-53 : ℤ) * (P T) ^ 4 :=
      mul_le_mul (mul_le_mul h8_le hα_le53 (by positivity) (by positivity)) hPT_le4
        (by positivity) (by positivity)
    exact lt_of_lt_of_le (lt_of_lt_of_le h2m_lt (h2m_le_pm.trans hpm_lt.le)) hbig
  have hloss_lt : ((n - m : ℕ) : ℝ) < (2 : ℝ) ^ 264 * α₀ ^ (-53 : ℤ) * (P T) ^ 4 := by
    have h1 := mul_lt_mul_of_pos_right hT_lt
      (show 0 < (2 : ℝ) ^ 251 * α₀ ^ (-52 : ℤ) * (P T) ^ 4 by positivity)
    have heq : (2 : ℝ) ^ 13 * α₀⁻¹ * ((2 : ℝ) ^ 251 * α₀ ^ (-52 : ℤ) * (P T) ^ 4) =
        (2 : ℝ) ^ 264 * α₀ ^ (-53 : ℤ) * (P T) ^ 4 := by
      rw [zpow_neg, zpow_neg, show (52 : ℤ) = (52 : ℕ) from rfl,
        show (53 : ℤ) = (53 : ℕ) from rfl, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
      have h264 : (2 : ℝ) ^ 13 * (2 : ℝ) ^ 251 = (2 : ℝ) ^ 264 := by rw [← pow_add]
      calc _ = ((2 : ℝ) ^ 13 * (2 : ℝ) ^ 251) * (α₀⁻¹ * (α₀⁻¹) ^ 52) * (P T) ^ 4 := by ring
        _ = (2 : ℝ) ^ 264 * (α₀⁻¹) ^ 53 * (P T) ^ 4 := by rw [h264, ← pow_succ']
    have h1' : (T : ℝ) * (2 : ℝ) ^ 251 * α₀ ^ (-52 : ℤ) * (P T) ^ 4 <
        (2 : ℝ) ^ 264 * α₀ ^ (-53 : ℤ) * (P T) ^ 4 := by
      calc (T : ℝ) * (2 : ℝ) ^ 251 * α₀ ^ (-52 : ℤ) * (P T) ^ 4
          = (T : ℝ) * ((2 : ℝ) ^ 251 * α₀ ^ (-52 : ℤ) * (P T) ^ 4) := by ring
        _ < (2 : ℝ) ^ 13 * α₀⁻¹ * ((2 : ℝ) ^ 251 * α₀ ^ (-52 : ℤ) * (P T) ^ 4) := h1
        _ = (2 : ℝ) ^ 264 * α₀ ^ (-53 : ℤ) * (P T) ^ 4 := heq
    exact hloss.trans_lt h1'
  have hn_lt : (n : ℝ) < (2 : ℝ) ^ 265 * α₀ ^ (-53 : ℤ) * (P T) ^ 4 := by
    have hsum_nat : (n : ℝ) = (m : ℝ) + ((n - m : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n = m + (n - m))
    have h265 : (2 : ℝ) ^ 264 * α₀ ^ (-53 : ℤ) * (P T) ^ 4 +
        (2 : ℝ) ^ 264 * α₀ ^ (-53 : ℤ) * (P T) ^ 4 =
        (2 : ℝ) ^ 265 * α₀ ^ (-53 : ℤ) * (P T) ^ 4 := by
      rw [show (2 : ℝ) ^ 265 = (2 : ℝ) ^ 264 * 2 by rw [pow_succ]]
      generalize (2 : ℝ) ^ 264 = c264
      ring
    exact hsum_nat.symm ▸ (add_lt_add hm_lt hloss_lt).trans_eq h265
  -- Take `logb 2` of both sides
  set L : ℝ := Real.logb 2 (1 / α₀)
  have hL_ge1 : 1 ≤ L := by
    have h1 : Real.logb 2 (2 : ℝ) ≤ Real.logb 2 (1 / α₀) :=
      Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num)
        (by rw [one_div]; exact hα₀_inv_ge2)
    rwa [Real.logb_self_eq_one (by norm_num)] at h1
  have hlog_n : Real.logb 2 (n : ℝ) < Real.logb 2 ((2 : ℝ) ^ 265 * α₀ ^ (-53 : ℤ) * (P T) ^ 4) :=
    Real.logb_lt_logb (by norm_num) (by exact_mod_cast (by omega : 0 < n)) hn_lt
  have hlog_rhs : Real.logb 2 ((2 : ℝ) ^ 265 * α₀ ^ (-53 : ℤ) * (P T) ^ 4) =
      265 + 53 * L + 4 * (T : ℝ) * (50 + 10 * L) := by
    have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
    have hlog_cstep : Real.logb 2 cstep⁻¹ = 50 + 10 * L := by
      have heq : cstep⁻¹ = (2 : ℝ) ^ 50 * (1 / α₀) ^ 10 := by
        dsimp only [cstep]
        rw [mul_inv, one_div, inv_pow]
        have h50 : ((2 : ℝ) ^ (-50 : ℤ))⁻¹ = (2 : ℝ) ^ 50 := by norm_num
        rw [h50]
      rw [heq, Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow, hlog2]
      push_cast; ring
    have hα_m53 : α₀ ^ (-53 : ℤ) = (1 / α₀) ^ 53 := by
      rw [zpow_neg, show (53 : ℤ) = (53 : ℕ) from rfl, zpow_natCast, one_div, inv_pow]
    rw [hα_m53, Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_pow, Real.logb_pow, hlog2]
    dsimp only [P]
    rw [Real.logb_pow, hlog_cstep]
    push_cast; ring
  have hfinal : 265 + 53 * L + 4 * (T : ℝ) * (50 + 10 * L) < (2 : ℝ) ^ 21 * α₀⁻¹ * L := by
    have h50 : 50 + 10 * L ≤ 60 * L := by linarith
    have h4T : 4 * (T : ℝ) * (50 + 10 * L) ≤ 240 * (2 : ℝ) ^ 13 * α₀⁻¹ * L := by
      have h1 : 4 * (T : ℝ) * (50 + 10 * L) ≤ 4 * ((2 : ℝ) ^ 13 * α₀⁻¹) * (60 * L) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hT_lt.le (by norm_num)) h50
          (by positivity) (by positivity)
      linarith
    have h1_le : 1 ≤ (1 / 2 : ℝ) * α₀⁻¹ * L := by nlinarith
    have hL_le : L ≤ (1 / 2 : ℝ) * α₀⁻¹ * L := by nlinarith
    have hconst : (265 / 2 : ℝ) + 53 / 2 + 240 * (2 : ℝ) ^ 13 < (2 : ℝ) ^ 21 := by norm_num
    have hpos : 0 < α₀⁻¹ * L := by positivity
    nlinarith
  linarith

/-- Pure-`ℕ` all-prime explicit corners threshold on `(Fin n → ZMod p)²` (generalizing the `p = 2`
Lacey–McClain regime uniformly to every prime `p ≥ 2` with explicit constant `2²¹`): for every
`q ≥ 2` and corner-free `A ⊆ (Fin n → ZMod p)²` with `p ^ (2 * n) ≤ q * A.card`,
`n < 2 ^ (2 ^ 21 * q * Nat.clog 2 q)`. -/
theorem lt_two_pow_laceyMcClain_of_isCornerFree (p : ℕ) [Fact p.Prime] {n q : ℕ} (hq : 2 ≤ q)
    {A : Finset ((Fin n → ZMod p) × (Fin n → ZMod p))}
    (hcf : IsCornerFree (A : Set ((Fin n → ZMod p) × (Fin n → ZMod p))))
    (hdens : p ^ (2 * n) ≤ q * A.card) :
    n < 2 ^ (2 ^ 21 * q * Nat.clog 2 q) := by
  by_cases hn0 : n = 0
  · subst hn0; exact Nat.two_pow_pos _
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hα_pos : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.mpr hq_pos
    have hα_le : (q : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ hq_pos (by norm_num)]
      norm_num
      exact_mod_cast hq
    have hdens_r : (q : ℝ)⁻¹ * (p : ℝ) ^ (2 * n) ≤ (A.card : ℝ) := by
      rw [inv_mul_le_iff₀ hq_pos]
      exact_mod_cast hdens
    have hmaster := logb_lt_laceyMcClain_of_isCornerFree p hn1 hα_pos hα_le hcf hdens_r
    rw [inv_inv, one_div, inv_inv] at hmaster
    have hlog_q : Real.logb 2 (q : ℝ) ≤ (Nat.clog 2 q : ℝ) := by
      have hpow : (q : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 q := by
        exact_mod_cast Nat.le_pow_clog (by decide) q
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hq_pos hpow
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
    have hlt_exp : Real.logb 2 (n : ℝ) < ((2 ^ 21 * q * Nat.clog 2 q : ℕ) : ℝ) := by
      have h1 : (2 : ℝ) ^ 21 * (q : ℝ) * Real.logb 2 (q : ℝ) ≤
          (2 : ℝ) ^ 21 * (q : ℝ) * (Nat.clog 2 q : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_q (by positivity)
      have hcast : ((2 ^ 21 * q * Nat.clog 2 q : ℕ) : ℝ) =
          (2 : ℝ) ^ 21 * (q : ℝ) * (Nat.clog 2 q : ℝ) := by push_cast; ring
      linarith
    by_contra hge
    push Not at hge
    have hge_r : (2 : ℝ) ^ (2 ^ 21 * q * Nat.clog 2 q) ≤ (n : ℝ) := by exact_mod_cast hge
    have hlog_ge := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hge_r
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog_ge
    linarith

private lemma card_div_pow_le_one (p n : ℕ) [Fact p.Prime]
    (A : Finset ((Fin n → ZMod p) × (Fin n → ZMod p))) :
    (A.card : ℝ) / (p : ℝ) ^ (2 * n) ≤ 1 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  refine (div_le_one (pow_pos (Nat.cast_pos.mpr hp.pos) _)).mpr ?_
  have hle : A.card ≤ Fintype.card ((Fin n → ZMod p) × (Fin n → ZMod p)) := card_le_univ A
  have hcard : (Fintype.card ((Fin n → ZMod p) × (Fin n → ZMod p)) : ℝ) = (p : ℝ) ^ (2 * n) := by
    rw [Fintype.card_prod, Nat.cast_mul, card_vec_zmod p n, ← pow_add, ← two_mul]
  exact (Nat.cast_le.mpr hle).trans hcard.le

private lemma logb_lt_two_pow_22_of_gt_half (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n)
    {A : Finset ((Fin n → ZMod p) × (Fin n → ZMod p))}
    (hcf : IsCornerFree (A : Set ((Fin n → ZMod p) × (Fin n → ZMod p))))
    (hgt : (1 / 2 : ℝ) < (A.card : ℝ) / (p : ℝ) ^ (2 * n)) :
    Real.logb 2 (n : ℝ) < (2 : ℝ) ^ 22 := by
  have hp : p.Prime := Fact.out
  have hp2n_pos : (0 : ℝ) < (p : ℝ) ^ (2 * n) := pow_pos (Nat.cast_pos.mpr hp.pos) _
  have hdens : (1 / 2 : ℝ) * (p : ℝ) ^ (2 * n) ≤ (A.card : ℝ) :=
    ((lt_div_iff₀ hp2n_pos).mp hgt).le
  have hmaster := logb_lt_laceyMcClain_of_isCornerFree p hn (by norm_num) le_rfl hcf hdens
  have hrhs : (2 : ℝ) ^ 21 * (1 / 2 : ℝ)⁻¹ * Real.logb 2 (1 / (1 / 2 : ℝ)) = (2 : ℝ) ^ 22 := by
    rw [show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num, Real.logb_self_eq_one (by norm_num)]
    norm_num
  rwa [hrhs] at hmaster

/-- All-prime explicit exponent-`1` corners cardinality bound on `𝔽_pⁿ × 𝔽_pⁿ` (`∀ n ≥ 4`,
generalizing Lacey–McClain's `p = 2` `O(4ⁿ log log n / log n)` bound uniformly to every prime
`p ≥ 2` with explicit constant `2²²`): `|A| ≤ 2²² · p^(2n) · (log₂ (log₂ n) / log₂ n)`. -/
theorem card_le_laceyMcClain_of_isCornerFree (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 4 ≤ n)
    {A : Finset ((Fin n → ZMod p) × (Fin n → ZMod p))}
    (hcf : IsCornerFree (A : Set ((Fin n → ZMod p) × (Fin n → ZMod p)))) :
    (A.card : ℝ) ≤ (2 : ℝ) ^ 22 * (p : ℝ) ^ (2 * n) *
      (Real.logb 2 (Real.logb 2 n) / Real.logb 2 n) := by
  have hp : p.Prime := Fact.out
  set X : ℝ := Real.logb 2 (n : ℝ)
  set Y : ℝ := Real.logb 2 X
  have hX_ge2 : 2 ≤ X := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 2)
      (by exact_mod_cast hn : (2 : ℝ) ^ 2 ≤ (n : ℝ))
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
    exact_mod_cast h
  have hY_ge1 : 1 ≤ Y := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 2) hX_ge2
    rwa [Real.logb_self_eq_one (by norm_num)] at h
  have hp2n_pos : (0 : ℝ) < (p : ℝ) ^ (2 * n) := pow_pos (Nat.cast_pos.mpr hp.pos) _
  by_contra hgt
  push Not at hgt
  set α₀ : ℝ := (A.card : ℝ) / (p : ℝ) ^ (2 * n)
  have hα₀_gt : (2 : ℝ) ^ 22 * (Y / X) < α₀ := by
    dsimp only [α₀]
    rw [lt_div_iff₀ hp2n_pos]
    linarith
  have hα₀_pos : 0 < α₀ := lt_trans (by positivity) hα₀_gt
  have hα₀_le1 : α₀ ≤ 1 := card_div_pow_le_one p n A
  by_cases hhalf : α₀ ≤ 1 / 2
  · have hdens : α₀ * (p : ℝ) ^ (2 * n) ≤ (A.card : ℝ) := by
      dsimp only [α₀]; rw [div_mul_cancel₀ _ hp2n_pos.ne']
    have hmaster := logb_lt_laceyMcClain_of_isCornerFree p (by omega) hα₀_pos hhalf hcf hdens
    have hinv_lt : α₀⁻¹ < X / ((2 : ℝ) ^ 22 * Y) := by
      rw [inv_lt_comm₀ hα₀_pos (by positivity)]
      have heq : (X / ((2 : ℝ) ^ 22 * Y))⁻¹ = (2 : ℝ) ^ 22 * (Y / X) := by
        field_simp [show X ≠ 0 by linarith, show Y ≠ 0 by linarith]
      rwa [heq]
    have hinv_le_X : 1 / α₀ ≤ X := by
      rw [one_div]
      have h1 : X / ((2 : ℝ) ^ 22 * Y) ≤ X := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ (2 : ℝ) ^ 22 * Y := by norm_num; linarith
        nlinarith
      linarith
    have hlog_le : Real.logb 2 (1 / α₀) ≤ Y :=
      Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hinv_le_X
    have hlog_pos : 0 < Real.logb 2 (1 / α₀) := by
      have h1 : (2 : ℝ) ≤ 1 / α₀ := by
        rw [one_div, le_inv_comm₀ (by norm_num) hα₀_pos]; norm_num; exact hhalf
      have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h1
      rw [Real.logb_self_eq_one (by norm_num)] at h2
      linarith
    have hbound : (2 : ℝ) ^ 21 * α₀⁻¹ * Real.logb 2 (1 / α₀) < X / 2 := by
      have h1 : (2 : ℝ) ^ 21 * α₀⁻¹ * Real.logb 2 (1 / α₀) <
          (2 : ℝ) ^ 21 * (X / ((2 : ℝ) ^ 22 * Y)) * Y := by
        have hlt1 := mul_lt_mul_of_pos_left hinv_lt (by positivity : (0 : ℝ) < (2 : ℝ) ^ 21)
        have hlt2 := mul_lt_mul_of_pos_right hlt1 hlog_pos
        have hle3 := mul_le_mul_of_nonneg_left hlog_le
          (show 0 ≤ (2 : ℝ) ^ 21 * (X / ((2 : ℝ) ^ 22 * Y)) by positivity)
        linarith
      have h2 : (2 : ℝ) ^ 21 * (X / ((2 : ℝ) ^ 22 * Y)) * Y = X / 2 := by
        have hYne : Y ≠ 0 := by linarith
        field_simp [hYne]
      linarith
    linarith
  · push Not at hhalf
    have hmaster := logb_lt_two_pow_22_of_gt_half p (by omega) hcf hhalf
    have hX_gt : (2 : ℝ) ^ 22 < X := by
      have h1 : (2 : ℝ) ^ 22 * (Y / X) < 1 := lt_of_lt_of_le hα₀_gt hα₀_le1
      have h2 := (div_lt_iff₀ (show 0 < X by linarith)).mp
        (show (2 : ℝ) ^ 22 * Y / X < 1 by linarith [mul_div_assoc ((2 : ℝ) ^ 22) Y X])
      have h3 : (2 : ℝ) ^ 22 ≤ (2 : ℝ) ^ 22 * Y := by
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 22 by positivity]
      linarith
    linarith

end Cslib.Combinatorics.Additive

end
