/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.CryptoNotes.Probability.Entropy.Definitions
import CslibFrontier.Foundations.CryptoNotes.Probability.Bernoulli
import CslibFrontier.Foundations.CryptoNotes.Probability.Divergence.KullbackLeibler
import CslibFrontier.Tactic.PositivityLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import CslibFrontier.Foundations.CryptoNotes.Probability.Expectation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The divergence between two coins, and what a divergence says about one event

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

open _root_.Real Law

variable {α : Type*} {μ ν : Law α} {p q r : ℝ}

theorem klDiv_coin (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1) : klDiv (coin p) (coin q)
    = binaryKL p q := by
  simp [klDiv_eq_sum, mass_coin p0 p1, mass_coin q0 q1, binaryKL]

theorem klAtMost_coin (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 < q) (q1 : q
    < 1) : KLAtMost (coin p) (coin q) (binaryKL p q) :=
  ⟨fun b _ => mem_support_iff_pos.2 (by rw [mass_coin q0.le q1.le]; split_ifs <;> linarith),
    (klDiv_coin p0 p1 q0.le q1.le).le⟩

@[simp] theorem binaryKL_self (p : ℝ) : binaryKL p p = 0 := by
    simp only [binaryKL, log_div_self, mul_zero, add_zero]

theorem binaryKL_nonneg (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 < q) (q1 : q < 1) : 0 ≤ binaryKL p q :=
  (klAtMost_coin p0 p1 q0 q1).nonneg

private theorem term_bounds (p0 : 0 ≤ p) (q0 : 0 < q) :
    p - q ≤ p * log (p / q) ∧ p * log (p / q) ≤ p * (p / q - 1) := by
  rcases p0.eq_or_lt with rfl | p0
  · simpa using q0.le
  refine ⟨?_, mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos p0 q0)) p0.le⟩
  have := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (div_pos p0 q0)) p0.le
  rwa [inv_div, mul_sub, mul_one, mul_div_cancel₀ _ p0.ne'] at this

theorem binaryKL_le_sq_div (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 < q) (q1 : q < 1) :
    binaryKL p q ≤ (p - q) ^ 2 / (q * (1 - q)) := by
  have := q0.ne'
  have := (sub_pos.2 q1).ne'
  refine (add_le_add (term_bounds p0 q0).2 (term_bounds (sub_nonneg.2 p1) (sub_pos.2
      q1)).2).trans_eq ?_
  field_simp
  ring

end Cslib.CryptoNotes
