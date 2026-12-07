/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.BooleanAnalysis.ParityLaw
import CslibFrontier.Foundations.Data.Code.MacWilliams
import CslibFrontier.Foundations.Data.Code.ZeroSumSubsets
import CslibFrontier.Probability.FoldValue
import Mathlib.Tactic.NormNum

/-!
# Tests: Fourier identities over `𝔽₂`

Exercises the MacWilliams identity on the zero code, whose dual is every word, where it says
that the binomial weights `((1 + λ) / 2) ^ (n - |z|) ((1 - λ) / 2) ^ |z|` sum to one; the expected
number of zero-sum subsets when every vector is zero, which is `2 ^ m`; the fold recursion on a
two-step counter; the span law for one vector; and the joint parity law, for one block and for two
blocks of different sizes at a nonuniform bit rate.
-/

open Finset Cslib Cslib.Code Cslib.Probability Cslib.BitString

/-- The MacWilliams identity for the zero code: the binomial weights sum to one. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] (lam : ℝ) :
    ∑ z : ι → ZMod 2,
      ((1 + lam) / 2) ^ (Fintype.card ι - hammingNorm z) * ((1 - lam) / 2) ^ hammingNorm z = 1 := by
  classical
  have h := sum_pow_hammingNorm_eq_card_mul_sum_orthogonal
    (⊥ : Submodule (ZMod 2) (ι → ZMod 2)) lam
  have hbot : univ.filter (· ∈ (⊥ : Submodule (ZMod 2) (ι → ZMod 2))) = {0} := by
    ext x
    simp
  have htop : univ.filter (· ∈ orthogonal (⊥ : Submodule (ZMod 2) (ι → ZMod 2))) = univ := by
    ext z
    simp [mem_orthogonal]
  rw [hbot, htop] at h
  simpa using h.symm

/-- When every vector is zero, all `2 ^ m` subsets have sum zero. -/
example (m n : ℕ) :
    ∑ s : Fin m → Fin n → ZMod 2, (∏ k, (if s k = 0 then (1 : ℝ) else 0)) *
        ((univ.filter fun a : Finset (Fin m) => ∑ k ∈ a, s k = 0).card : ℝ) = 2 ^ m := by
  rw [sum_prod_mul_card_filter_sum_eq_zero (fun _ : Fin m => fun v : Fin n → ZMod 2 =>
    if v = 0 then (1 : ℝ) else 0) (by simp)]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte, dotProduct_zero,
    Fintype.card_fin, sum_const, card_univ, Fintype.card_pi, ZMod.card, prod_const, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, ne_eq, pow_eq_zero_iff', OfNat.ofNat_ne_zero, false_and,
    not_false_eq_true, mul_div_cancel_left₀]
  change (1 + (-1 : ℝ) ^ (0 : ℕ)) ^ m = 2 ^ m
  norm_num

/-- A two-step counter: adding independent fair bits, the expected count is `1`. -/
example : foldValue (fun s (c : Bool) => s + if c then (1 : ℝ) else 0) id
    (fun _ _ => 1 / 2) 2 0 = 1 := by
  simp [foldValue_succ]
  norm_num

/-- With one random vector, the span law averages `φ` over the lines `K ∙ v`. -/
example {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype V]
    (φ : Submodule K V → ℝ) (Q : ℕ → V → ℝ) :
    ∑ ω : Fin 1 → V, (∏ j : Fin 1, Q j (ω j)) * φ (Submodule.span K (Set.range ω)) =
      ∑ v, Q 0 v * φ (K ∙ v) := by
  rw [sum_prod_mul_span_range_eq_foldValue, foldValue_succ]
  simp

/-- One block: the parity law is the piling-up lemma. -/
example (p : ℝ) (n : ℕ) (b : Bool) :
    bernoulliAverage p (fun x : Fin n → Bool =>
        if ∀ g : Unit, parityOn {i | (fun _ => ()) i = g} x = b then 1 else 0) =
      (1 + (-1) ^ b.toNat * (1 - 2 * p) ^ n) / 2 := by
  rw [bernoulliAverage_forall_parityOn_eq]
  simp

/-- Two blocks of sizes `1` and `2` and bit rate `1 / 3`: block `0` has odd parity and block `1`
even parity with probability `(1 - 1 / 3) / 2 * (1 + 1 / 9) / 2 = 1 / 3 * 5 / 9 = 5 / 27`. -/
example : bernoulliAverage (1 / 3 : ℝ) (fun x : Fin 3 → Bool =>
      if ∀ g : Fin 2, parityOn {i | (if i = 0 then (0 : Fin 2) else 1) = g} x =
        (if g = 0 then true else false) then 1 else 0) = 5 / 27 := by
  refine (bernoulliAverage_forall_parityOn_eq (1 / 3 : ℝ)
    (fun i : Fin 3 => if i = 0 then (0 : Fin 2) else 1)
    (fun g => if g = 0 then true else false)).trans ?_
  have h0 : #{i : Fin 3 | (if i = 0 then (0 : Fin 2) else 1) = 0} = 1 := by decide
  have h1 : #{i : Fin 3 | (if i = 0 then (0 : Fin 2) else 1) = 1} = 2 := by decide
  rw [Fin.prod_univ_two, h0, h1]
  norm_num
