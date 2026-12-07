/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Data.Code.MRRW
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Krawtchouk polynomials, Delsarte's LP bound, and the first MRRW bound

Client-side `module
-- upstream: local-only (tests)` tests checking public API visibility, concrete Krawtchouk evaluations and
smallest-root identities, concrete Delsarte LP and finite MRRW1 bounds, asymptotic MRRW1 boundary
values, and axiom hygiene (`{propext, Classical.choice, Quot.sound}`).
-/

namespace CslibFrontierTests.Foundations.Data.Code.MRRW

open Cslib Cslib.Code

/-! ### Concrete Krawtchouk polynomial and smallest-root checks -/

/-- `K_1(x; 4) = 4 - 2 x` has smallest root `2`. -/
example : krawtchoukSmallestRoot 4 1 = 2 := by
  have h := krawtchouk_eval_smallestRoot (n := 4) (k := 1) le_rfl (by omega)
  simp only [krawtchouk_one, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X, Nat.cast_ofNat] at h
  linarith

/-- Strict interlacing at `n = 6, t = 1`: `r₁(6, 2) < r₁(6, 1) = 3`. -/
example : krawtchoukSmallestRoot 6 2 < 3 := by
  have h1 : krawtchoukSmallestRoot 6 1 = 3 := by
    have h := krawtchouk_eval_smallestRoot (n := 6) (k := 1) le_rfl (by omega)
    simp only [krawtchouk_one, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, Nat.cast_ofNat] at h
    linarith
  exact h1 ▸ krawtchoukSmallestRoot_succ_lt (n := 6) (t := 1) le_rfl (by omega)

/-- Windowed smallest-root bound at `n = 8, t = 4, m = 2`: `r₁(8, 4) ≤ 4 - √18 / 2`. -/
example : krawtchoukSmallestRoot 8 4 ≤ 4 - (1 / 2) * Real.sqrt 18 := by
  have h := krawtchoukSmallestRoot_le_window (n := 8) (t := 4) (m := 2)
    (by omega) (by omega) (by omega)
  norm_num at h ⊢
  exact h

/-! ### Concrete Delsarte LP, finite MRRW1, and asymptotic boundary checks -/

/-- Concrete nontrivial Delsarte LP bound for `n = 4, d = 3`: choosing `α 0 = 2, α 1 = 1`
(`f(x) = 2 K₀(x; 4) + K₁(x; 4) = 6 - 2 x`, nonpositive on `{3, 4}`) proves `|C| ≤ 3 < 16` for
every nonempty binary code of length `4` and minimum distance `≥ 3`, and the hypotheses are
non-vacuously witnessed by the repetition code `{0000, 1111}`. -/
example :
    (∀ C : Finset (Fin 4 → Bool), C.Nonempty → (3 : ℕ∞) ≤ minDist (C : Set (Fin 4 → Bool)) →
      (C.card : ℝ) ≤ 3) ∧
    let C₀ : Finset (Fin 4 → Bool) := {fun _ => false, fun _ => true}
    C₀.Nonempty ∧ (3 : ℕ∞) ≤ minDist (C₀ : Set (Fin 4 → Bool)) := by
  refine ⟨fun C hC hd => ?_, ⟨fun _ => false, by simp⟩, ?_⟩
  · let α : ℕ → ℝ := fun k => match k with | 0 => 2 | 1 => 1 | _ => 0
    have hlp := delsarte_lp_bound_of_coeffs hC hd α (by norm_num [α])
      (fun k _ => by rcases k with _ | _ | k <;> norm_num [α])
      (fun j hj => by
        simp only [Fintype.card_fin, Finset.mem_Icc] at hj
        have hj' : j = 3 ∨ j = 4 := by omega
        rcases hj' with rfl | rfl <;>
          simp [Finset.sum_range_succ, α, krawtchouk_zero, krawtchouk_one] <;> norm_num)
    simp only [Fintype.card_fin, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.choose, α] at hlp
    norm_num at hlp
    exact_mod_cast hlp
  · rw [le_minDist_iff]
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact Nat.cast_le.mpr (by decide)
    · exact Nat.cast_le.mpr (by decide)
    · exact absurd rfl hxy

/-- Concrete finite MRRW1 bound for `n = 4, d = 2, t = 1`: `r₁(4, 1) = 2 ≤ d`, so every binary
code of length `4` and minimum distance `≥ 2` has size at most `4 · C(4, 2) = 24`. -/
example (C : Finset (Fin 4 → Bool)) (hd : (2 : ℕ∞) ≤ minDist (C : Set (Fin 4 → Bool))) :
    (C.card : ℝ) ≤ 24 := by
  have hr : krawtchoukSmallestRoot (Fintype.card (Fin 4)) 1 ≤ (2 : ℕ) := by
    rw [Fintype.card_fin]
    have h := krawtchouk_eval_smallestRoot (n := 4) (k := 1) le_rfl (by omega)
    simp only [krawtchouk_one, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, Nat.cast_ofNat] at h
    norm_num
    linarith
  have hcard := mrrw1_card_le hd (t := 1) le_rfl (by simp) hr
  simp only [Fintype.card_fin] at hcard
  norm_num [Nat.choose] at hcard
  exact_mod_cast hcard

/-- Boundary values of `mrrw1Rate`: `mrrw1Rate 0 = 1` and `mrrw1Rate (1 / 2) = 0`. -/
example : mrrw1Rate 0 = 1 ∧ mrrw1Rate (1 / 2) = 0 := by
  constructor
  · have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    simp [mrrw1Rate, one_div, Real.binEntropy_two_inv, div_self hlog2]
  · have hsq : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
      rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [mrrw1Rate, hsq, sub_self, Real.binEntropy_zero, zero_div]

/-! ### Axiom hygiene checks -/

/-- info: 'Cslib.Code.krawtchouk_christoffel_darboux' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Code.krawtchouk_christoffel_darboux

/-- info: 'Cslib.Code.delsarte_lp_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Code.delsarte_lp_bound

/-- info: 'Cslib.Code.card_krawtchouk_roots' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Code.card_krawtchouk_roots

/-- info: 'Cslib.Code.krawtchoukSmallestRoot_succ_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Code.krawtchoukSmallestRoot_succ_lt

/-- info: 'Cslib.Code.one_le_krawtchoukSmallestRoot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Code.one_le_krawtchoukSmallestRoot

/-- info: 'Cslib.Code.krawtchouk_rayleigh_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Code.krawtchouk_rayleigh_bound

/-- info: 'Cslib.Code.krawtchoukSmallestRoot_le_window' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Code.krawtchoukSmallestRoot_le_window

/-- info: 'Cslib.Code.mrrw1_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Code.mrrw1_card_le

/-- info: 'Cslib.Code.mrrw1_rate_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Code.mrrw1_rate_le

/-- info: 'Cslib.Code.eventually_rate_le_mrrw1' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Code.eventually_rate_le_mrrw1

end CslibFrontierTests.Foundations.Data.Code.MRRW
