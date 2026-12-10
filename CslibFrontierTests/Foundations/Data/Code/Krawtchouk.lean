/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Data.Code.Krawtchouk
import Mathlib.Tactic.NormNum

/-!
# Tests for Binary Krawtchouk Polynomials and Delsarte's LP Bound

Concrete evaluations and non-vacuity witnesses for `CslibFrontier.Foundations.Data.Code.Krawtchouk`:
* concrete values of `krawtchouk 3 k` for `k = 0, 1, 2` at `x = 0, 1, 2, 3`, and Christoffel–Darboux
  specialization at `n = 3, t = 1`;
* Krawtchouk expansion coefficients of a linear combination;
* sharp Delsarte LP bound `|C| ≤ 2` for a binary code of length `3` and minimum distance `3`,
  witnessed by the repetition code `{000, 111}` and dual polynomial `1 + (1 / 3) * K_1(X; 3)`.
-/

namespace CslibFrontierTests.Foundations.Data.Code.Krawtchouk

open Cslib.Code

example :
    (krawtchouk 3 0).eval 2 = 1 ∧
    (krawtchouk 3 1).eval 2 = -1 ∧
    (krawtchouk 3 2).eval 1 = -1 ∧
    (krawtchouk 3 2).eval 3 = 3 := by
  have h21 := krawtchouk_eval_one (n := 3) (by omega) 2
  have h23 := krawtchouk_eval_self 3 2
  simp only [krawtchouk_zero, krawtchouk_one, Polynomial.eval_one, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_X, h21,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, h23]
  norm_num [Nat.choose]

example :
    krawtchoukCoeff 3 (krawtchouk 3 1 + Polynomial.C (2 : ℝ) * krawtchouk 3 2) 1 = 1 ∧
    krawtchoukCoeff 3 (krawtchouk 3 1 + Polynomial.C (2 : ℝ) * krawtchouk 3 2) 2 = 2 := by
  refine ⟨?_, ?_⟩
  · rw [krawtchoukCoeff_add, krawtchoukCoeff_C_mul, krawtchoukCoeff_krawtchouk (by omega),
      krawtchoukCoeff_krawtchouk (by omega)]
    norm_num
  · rw [krawtchoukCoeff_add, krawtchoukCoeff_C_mul, krawtchoukCoeff_krawtchouk (by omega),
      krawtchoukCoeff_krawtchouk (by omega)]
    norm_num

example :
    ((2 : ℝ) / (Nat.choose 3 1 : ℝ)) *
        ((krawtchouk 3 2).eval 1 * (krawtchouk 3 1).eval 2 -
          (krawtchouk 3 1).eval 1 * (krawtchouk 3 2).eval 2) =
      2 * (2 - 1 : ℝ) * ∑ k ∈ Finset.range 2,
        (krawtchouk 3 k).eval 1 * (krawtchouk 3 k).eval 2 / (Nat.choose 3 k : ℝ) := by
  have hcd := krawtchouk_christoffel_darboux (n := 3) (t := 1) (by omega) 1 2
  norm_num at hcd ⊢
  exact hcd

example :
    let w0 : Fin 3 → Bool := fun _ => false
    let w1 : Fin 3 → Bool := fun _ => true
    let C : Finset (Fin 3 → Bool) := {w0, w1}
    C.card = 2 ∧
    distanceDistribution C 0 = 1 ∧
    (C.card : ℝ) ≤
      (∑ k ∈ Finset.range 4,
        (if k = 0 then (1 : ℝ) else if k = 1 then 1 / 3 else 0) *
          (Nat.choose 3 k : ℝ)) / 1 := by
  intro w0 w1 C
  have hne : w0 ≠ w1 := fun h => by
    have := congrFun h 0
    simp [w0, w1] at this
  have hCne : C.Nonempty := ⟨w0, by simp [C]⟩
  have hcard : C.card = 2 := Finset.card_pair hne
  have hd : (3 : ℕ∞) ≤ minDist (C : Set (Fin 3 → Bool)) := by
    refine le_minDist_iff.mpr fun x hx y hy hxy => ?_
    simp only [C, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · have hdist : hammingDist w0 w1 = 3 := by decide
      simp [hdist]
    · have hdist : hammingDist w1 w0 = 3 := by decide
      simp [hdist]
    · exact absurd rfl hxy
  refine ⟨hcard, distanceDistribution_zero hCne, ?_⟩
  let α : ℕ → ℝ := fun k => if k = 0 then 1 else if k = 1 then 1 / 3 else 0
  have hbound := delsarte_lp_bound_of_coeffs hd α (by simp [α])
    (fun k _ => by dsimp [α]; split_ifs <;> norm_num)
    (fun j hj => by
      have hj3 : j = 3 := by
        simp only [Finset.mem_Icc, Fintype.card_fin] at hj
        omega
      subst hj3
      simp only [Fintype.card_fin, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      dsimp [α]
      simp only [krawtchouk_zero, krawtchouk_one, Polynomial.eval_one, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_X]
      norm_num)
  simp only [Fintype.card_fin, α] at hbound
  exact hbound

end CslibFrontierTests.Foundations.Data.Code.Krawtchouk
