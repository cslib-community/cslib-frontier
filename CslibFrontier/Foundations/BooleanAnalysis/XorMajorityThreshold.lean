/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialCorrelationAllField
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Thresholds of low-degree polynomials do not compute the xor of majorities

A threshold of few Boolean functions that are polynomials of low degree over a field cannot compute
`xorMajority k ℓ`, the exclusive or of the majorities of `k` blocks of `ℓ` bits: if the
exclusive or is true exactly when more than half of `N` functions `I w` are true, then some
function of the family has signed correlation at least `1 / (2 N)` with it, so
`1 / 2 ≤ N * (4 d / √ℓ) ^ k` by the correlation bound of Chattopadhyay, Hatami, Lee, Lovett, Tal
and Viola (`Cslib.BitString.abs_expect_signVal_xorMajority_mul_signVal_le_allField`). This is the
step of the proof that `PP^{⊕P}` is strictly contained in `PSPACE` relative to an oracle that
turns a machine into polynomials and a majority into a threshold.

## Main results

* `Cslib.BitString.not_forall_xorMajority_iff_threshold`: no threshold of `N` polynomials of degree
  at most `d` computes `xorMajority k ℓ` when `2 N (4 d / √ℓ) ^ k < 1`.

## References

* [E. Chattopadhyay, P. Hatami, C. H. Lee, S. Lovett, A. Tal, E. Viola, *Exponential Correlation
  Bounds for Polynomials*][CHLLTV2026]
* [L. Fortnow, *Resolving the Open Oracle Questions of Worlds to Die Harder
  For*][Fortnow2026Oracle], Problem 5.5, the lemma on thresholds and correlation
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

/-- **No threshold of few low-degree polynomials computes `xorMajority`.** Let `N` Boolean
functions `I w` on `k * ℓ` bits, for odd `ℓ`, be polynomials of degree at most `d` over a field,
and suppose `2 N (4 d / √ℓ) ^ k < 1`. Then `xorMajority k ℓ` is not true exactly where more than
half of the `I w` are. -/
theorem not_forall_xorMajority_iff_threshold {F : Type*} [Field F] {W : Type*} [Fintype W]
    {k m d : ℕ} (hk : 1 ≤ k) (I : W → BooleanFunction (k * (2 * m + 1)))
    (hI : ∀ w, (fun x => bitVal F (I w x)) ∈ lowDegree F (Fin (k * (2 * m + 1))) d)
    (hsmall : 2 * (Fintype.card W : ℝ) * (4 * (d : ℝ) / √((2 * m + 1 : ℕ) : ℝ)) ^ k < 1) :
    ¬ ∀ x, xorMajority k (2 * m + 1) x = true ↔ Fintype.card W < 2 * #{w | I w x = true} := by
  classical
  intro h
  have hpt (x : BitString (k * (2 * m + 1))) :
      (if xorMajority k (2 * m + 1) x = true then (1 : ℝ) else 0) ≤
        ∑ w, signVal (xorMajority k (2 * m + 1) x) * signVal (I w x) := by
    have hsum : ∑ w, signVal (I w x) = (Fintype.card W : ℝ) - 2 * #{w | I w x = true} := by
      have : ∀ w, signVal (I w x) = 1 - 2 * (if I w x = true then (1 : ℝ) else 0) := fun w => by
        cases I w x <;> norm_num [signVal]
      simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
      simp
    rw [← Finset.mul_sum, hsum]
    by_cases hH : xorMajority k (2 * m + 1) x = true
    · have := (h x).mp hH
      simp only [hH, ite_true, signVal_true]
      cast_linarith [this]
    · have := mt (h x).mpr hH
      have h' : 2 * (#{w | I w x = true} : ℝ) ≤ Fintype.card W := by
        exact_mod_cast not_lt.mp this
      have hfalse : xorMajority k (2 * m + 1) x = false := by simpa using hH
      simp only [hfalse, Bool.false_eq_true, ite_false, signVal_false]
      linarith
  have hhalf : 𝔼 x, (if xorMajority k (2 * m + 1) x = true then (1 : ℝ) else 0) = 1 / 2 := by
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, Finset.card_univ, BitString.card]
    have := card_filter_xorMajority_eq (m := m) hk true
    have hpos : (0 : ℝ) < 2 ^ (k * (2 * m + 1)) := by positivity
    have h2 : (2 : ℝ) * #{x : BitString (k * (2 * m + 1)) | xorMajority k (2 * m + 1) x = true} =
        2 ^ (k * (2 * m + 1)) := by exact_mod_cast this
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    field_simp
    linarith
  have hle : 𝔼 x, (if xorMajority k (2 * m + 1) x = true then (1 : ℝ) else 0) ≤
      𝔼 x, ∑ w, signVal (xorMajority k (2 * m + 1) x) * signVal (I w x) :=
    Finset.expect_le_expect fun x _ => hpt x
  rw [hhalf, Finset.expect_sum_comm] at hle
  have hbound : ∑ w, 𝔼 x, signVal (xorMajority k (2 * m + 1) x) * signVal (I w x) ≤
      Fintype.card W * (4 * (d : ℝ) / √((2 * m + 1 : ℕ) : ℝ)) ^ k := by
    calc _ ≤ ∑ _w : W, (4 * (d : ℝ) / √((2 * m + 1 : ℕ) : ℝ)) ^ k :=
          Finset.sum_le_sum fun w _ =>
            (le_abs_self _).trans (abs_expect_signVal_xorMajority_mul_signVal_le_allField
              (F := F) (odd_two_mul_add_one m) (hI w))
      _ = _ := by simp
  linarith

end Cslib.BitString
