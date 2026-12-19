/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/
module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.PerfectHashFamily.Basic
public import Mathlib.Data.Fintype.Powerset
import CslibFrontier.Foundations.Combinatorics.FiniteCover.Basic
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Computability.Complexity.Parameterized.ColorCoding.Randomized
import CslibFrontier.Foundations.Analysis.SpecialFunctions.DescFactorialExp
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Trading the number of colors against the size of a perfect hash family

For a window ending at b of width d + 1, use about b²/d colors. This keeps both
the number of colorings and the number of sets of at most d deleted colors small.
The bounds are original applications of the birthday estimate and finite covering.

## Main results

* `exists_windowColorings` bounds the number of colorings and the state count per coloring.
-/

namespace Cslib
open Finset

private theorem exp_bound (d : ℕ) : Real.exp d ≤ (3 : ℝ) ^ d := by
  rw [← mul_one (d : ℝ), Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _

open Classical in
private theorem colorMiss (n b d c : ℕ) (hc : 2 * b ≤ c) (pos : 0 < c)
    (div : b * b ≤ d * c) (S : Finset (Fin n)) (sz : #S = b) :
    3 ^ d * Fintype.card {h : Fin n → Fin c // ¬ Set.InjOn h S} ≤
      (3 ^ d - 1) * Fintype.card (Fin n → Fin c) := by
  let A := univ.filter (fun h : Fin n → Fin c => Set.InjOn h S)
  have lower : (Fintype.card (Fin n → Fin c) : ℝ) ≤ (3 : ℝ) ^ d * #A := by
    have cp : (0 : ℝ) < c := by exact_mod_cast pos
    have h : (b : ℝ) * (b - 1 : ℝ) / c ≤ d := by
      apply (div_le_iff₀ cp).mpr
      exact le_trans (by nlinarith : (b : ℝ) * (b - 1 : ℝ) ≤ b * (b : ℝ))
        (by exact_mod_cast div)
    have cnt : 0 < (Fintype.card (Fin n → Fin c) : ℝ) := by
      have : NeZero c := ⟨pos.ne'⟩
      positivity
    have e : (3 ^ d : ℝ)⁻¹ ≤ (#A : ℝ) / Fintype.card (Fin n → Fin c) := by
      unfold A
      rw [Complexity.ColorCoding.colorful_prob_eq S pos, sz]
      refine le_trans (inv_anti₀ (Real.exp_pos _) (exp_bound d)) ?_
      rw [← Real.exp_neg]
      exact (Real.exp_le_exp.mpr (neg_le_neg h)).trans
        (Nat.exp_le_descFactorial_div_pow pos (by omega))
    rw [le_div_iff₀ cnt, inv_mul_le_iff₀ (by positivity)] at e
    exact e
  have nle : Fintype.card (Fin n → Fin c) ≤ 3 ^ d * #A := by exact_mod_cast lower
  rw [Fintype.card_subtype]
  have add := card_filter_add_card_filter_not (s := univ)
    (fun h : Fin n → Fin c => Set.InjOn h S)
  rw [card_univ] at add
  change #A + _ = _ at add
  rw [Nat.sub_mul, one_mul]
  apply Nat.le_sub_of_add_le
  rw [← add, mul_add]
  omega

private theorem enoughTrials (n r : ℕ) (hr : 0 < r) :
    2 ^ n * (r - 1) ^ ((n + 1) * r) < r ^ ((n + 1) * r) := by
  have pos : (0 : ℝ) < r := by exact_mod_cast hr
  have h : (1 - 1 / (r : ℝ)) ^ ((n + 1) * r) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    apply le_trans _ (Real.exp_le_half_pow (n + 1) (le_refl _))
    apply Real.one_sub_pow_le_exp
    · exact (div_le_one pos).mpr (by exact_mod_cast hr)
    · push_cast
      rw [mul_assoc, mul_one_div, div_self pos.ne', mul_one]
  rw [show (1 : ℝ) - 1 / r = (r - 1 : ℝ) / r by rw [sub_div, div_self pos.ne']] at h
  have e : (2 : ℝ) ^ n * ((r : ℝ) - 1) ^ ((n + 1) * r) < (r : ℝ) ^ ((n + 1) * r) := by
    rw [← div_lt_one (by positivity : 0 < (r : ℝ) ^ ((n + 1) * r)), mul_div_assoc,← div_pow]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by positivity)) ?_
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (show 1 ≤ r from hr) (R := ℝ)] at e
  exact_mod_cast e

/-- A perfect hash family adapted to clearing at most d colors. The first
bound counts trials and the second bounds the number of possible cleared sets. -/
public theorem exists_windowColorings (n b d : ℕ) (hd : 0 < d) (db : d ≤ b) :
    ∃ (c : ℕ) (P : Finset (Fin n → Fin c)), IsPerfectHashFamily P b ∧
      #P ≤ (n + 1) * 3 ^ d ∧
      #{T : Finset (Fin c) | #T ≤ d} ≤ (6 * (b / d + 1) ^ 2) ^ d := by
  classical
  let u := b / d + 1
  let c := 2 * b * u
  have bu : b ≤ d * u := (Nat.div_lt_iff_lt_mul hd |>.mp
    (Nat.lt_succ_self (b / d))).le.trans_eq (Nat.mul_comm _ _)
  have cp : 0 < c := by
    have : 0 < b := by omega
    unfold c u
    positivity
  have bc : 2 * b ≤ c := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have div : b * b ≤ d * c := by unfold c; nlinarith [Nat.mul_le_mul_right b bu]
  let W := {S : Finset (Fin n) // #S = b}
  have : NeZero c := ⟨cp.ne'⟩
  have small : Fintype.card W * (3 ^ d - 1) ^ ((n + 1) * 3 ^ d) <
      (3 ^ d) ^ ((n + 1) * 3 ^ d) := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) (enoughTrials n (3 ^ d) (by positivity))
    have := Fintype.card_le_of_injective (fun v : W => v.val) Subtype.val_injective
    simpa using this
  obtain ⟨H, hit⟩ := exists_cover_of_scaled_card_lt
    (fun f : Fin n → Fin c => fun S : W => Set.InjOn f S.val)
    (3 ^ d - 1) (3 ^ d) ((n + 1) * 3 ^ d)
    (fun S => colorMiss n b d c bc cp div S.val S.property) small
  refine ⟨c, univ.image H,?_, card_image_le.trans (by simp),?_⟩
  · intro S eq
    obtain ⟨i, hi⟩ := hit ⟨S, eq⟩
    exact ⟨_, mem_image_of_mem H (mem_univ i), hi⟩
  · rw [card_filter_card_le_eq_sum_choose, Fintype.card_fin]
    let t := 2 * u ^ 2
    have ht : 0 < t := by unfold t u; positivity
    have tc : c ≤ d * t := by unfold c t; nlinarith [Nat.mul_le_mul_right u bu]
    have tp : (0 : ℝ) < t := by exact_mod_cast ht
    have e := sum_choose_le_exp_mul_pow c d t (by exact_mod_cast (show 1 ≤ t from ht))
    have ub : Real.exp ((c : ℝ) / t) ≤ (3 : ℝ) ^ d := by
      have h : (c : ℝ) / t ≤ d := (div_le_iff₀ tp).mpr (by exact_mod_cast tc)
      exact (Real.exp_le_exp.mpr h).trans (exp_bound d)
    have h := e.trans (mul_le_mul_of_nonneg_right ub (by positivity : 0 ≤ (t : ℝ) ^ d))
    rw [← mul_pow] at h
    have size : (∑ j ∈ range (d + 1), c.choose j) ≤ (3 * t) ^ d := by exact_mod_cast h
    rw [show 3 * t = 6 * (b / d + 1) ^ 2 by unfold t u; ring] at size
    exact size

end Cslib
