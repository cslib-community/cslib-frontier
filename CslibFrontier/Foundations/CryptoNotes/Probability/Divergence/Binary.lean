/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.CryptoNotes.Probability.Entropy.Definitions
import CslibFrontier.Foundations.CryptoNotes.LinearAlgebra.Estimates
import CslibFrontier.Foundations.CryptoNotes.Probability.Bernoulli
import CslibFrontier.Foundations.CryptoNotes.Probability.Divergence.KullbackLeibler
import CslibFrontier.Foundations.CryptoNotes.Probability.Divergence.Pinsker
import CslibFrontier.Foundations.CryptoNotes.Probability.Events
import CslibFrontier.Tactic.PositivityLemma
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # The divergence between two coins, and what a divergence says about one event

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes



open _root_.Real Law Cslib.CryptoNotes.Real

variable {α : Type*} {μ ν : Law α} {p q r : ℝ}

theorem klDiv_coin (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1) : klDiv (coin p) (coin q)
    = binaryKL p q := by
  simp [klDiv_eq_sum, mass_coin p0 p1, mass_coin q0 q1, binaryKL]

theorem klAtMost_coin (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 < q) (q1 : q
    < 1) : KLAtMost (coin p) (coin q) (binaryKL p q) :=
  ⟨fun b _ => mem_support_iff_pos.2 (by rw [mass_coin q0.le q1.le]; split_ifs <;> linarith),
    (klDiv_coin p0 p1 q0.le q1.le).le⟩

theorem klAtMost_bernoulli (ι : Type*) [Fintype ι] (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 < q) (q1 : q
    < 1) :
    KLAtMost (bernoulliBits ι p) (bernoulliBits ι q) (Fintype.card ι * binaryKL p q) :=
  (KLAtMost.pi fun _ : ι =>
      (klAtMost_coin p0 p1 q0 q1).map fun b => if b then (1 : ZMod 2) else 0).mono (by simp)

/-- Data processing, for a single event. -/
theorem binaryKL_pr_le_klDiv (h : μ.support ⊆ ν.support) (E : α → Prop) : binaryKL (μ.pr E) (ν.pr E)
    ≤ klDiv μ ν := by
  classical
  have := klDiv_map_le h fun a => decide (E a)
  rw [map_eq_coin, map_eq_coin,
      klDiv_coin (pr_nonneg _ _) (pr_le_one _ _) (pr_nonneg _ _) (pr_le_one _ _)] at this
  simpa only [decide_eq_true_eq] using this

/-- An event that is exponentially unlikely under `ν` is unlikely under `μ`. -/
theorem pr_mul_neg_log_pr_le_klDiv_add (h : μ.support ⊆ ν.support) (E : α → Prop) :
    μ.pr E * -log (ν.pr E) ≤ klDiv μ ν + log 2 := by
  classical
  rcases (ν.pr_nonneg E).eq_or_lt with zero | pos
  · simpa [← zero] using add_nonneg (klDiv_nonneg h) (log_nonneg one_le_two)
  have := ex_le_klDiv_add h (φ := fun a => if E a then -log (ν.pr E) else 0) (c := log 2) (by
    simp only [apply_ite exp, ex_ite, exp_zero]
    rw [exp_neg, exp_log pos, exp_log two_pos, mul_inv_cancel₀ pos.ne']
    linarith)
  rwa [ex_ite, mul_zero, add_zero] at this

@[simp] theorem binaryKL_self (p : ℝ) : binaryKL p p = 0 := by
    simp only [binaryKL, log_div_self, mul_zero, add_zero]

theorem binaryKL_one_sub (p q : ℝ) : binaryKL (1 - p) (1 - q) = binaryKL p q := by
  rw [binaryKL, binaryKL, sub_sub_cancel, sub_sub_cancel, add_comm]

private theorem mul_log_div (p : ℝ) (q0 : 0 < q) : p * log (p / q) = p * log p - p * log q := by
  by_cases h : p = 0
  · simp [h]
  · rw [log_div h q0.ne', mul_sub]

/-- The divergence is the cross entropy minus the entropy. -/
theorem binaryKL_eq_sub_binaryEntropy (p : ℝ) (q0 : 0 < q) (q1 : q < 1) :
    binaryKL p q = -(p * log q) - (1 - p) * log (1 - q) - log 2 * binaryEntropy p := by
  have two : log 2 ≠ 0 := (log_pos one_lt_two).ne'
  rw [binaryKL, mul_log_div _ q0, mul_log_div _ (sub_pos.2 q1), binaryEntropy, logb, logb,
      ← mul_div_assoc,
    ← mul_div_assoc, ← sub_div, mul_div_cancel₀ _ two]
  ring

theorem binaryKL_half (p : ℝ) : binaryKL p (1 / 2) = log 2 * (1 - binaryEntropy p) := by
  rw [binaryKL_eq_sub_binaryEntropy p (by
      norm_num) (by norm_num), show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div,
    log_inv]
  ring

theorem binaryKL_nonneg (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 < q) (q1 : q < 1) : 0 ≤ binaryKL p q :=
  (klAtMost_coin p0 p1 q0 q1).nonneg

/-- Pinsker's inequality for coins. -/
theorem two_mul_sq_le_binaryKL (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 < q) (q1 : q < 1) : 2 * (p - q) ^ 2
    ≤ binaryKL p q := by
  have := two_mul_sq_pr_sub_le_klDiv (klAtMost_coin p0 p1 q0 q1).1 (· = true)
  rwa [pr_coin p0 p1, pr_coin q0.le q1.le, klDiv_coin p0 p1 q0.le q1.le] at this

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

/-- The divergence of two coins is at least that of two Poisson laws with the same means. -/
theorem mul_log_div_sub_add_le_binaryKL (p1 : p ≤ 1) (q1 : q < 1) : p * log (p / q) - p + q
    ≤ binaryKL p q := by
  rw [binaryKL]
  linarith [(term_bounds (sub_nonneg.2 p1) (sub_pos.2 q1)).1]

theorem sq_div_add_le_binaryKL (q0 : 0 < q) (q1 : q < 1) (le : q ≤ p) (p1 : p ≤ 1) :
    (p - q) ^ 2 / (p + q) ≤ binaryKL p q := by
  have p0 := q0.trans_le le
  have bound := le_log_one_add_of_nonneg (sub_nonneg.2 ((one_le_div q0).2 le))
  have := q0.ne'
  have := (add_pos p0 q0).ne'
  rw [add_sub_cancel, show p / q - 1 + 2 = (p + q) / q by field_simp; ring] at bound
  have e : (p - q) ^ 2 / (p + q) = p * (2 * (p / q - 1) / ((p + q) / q)) - p + q :=
      by field_simp; ring
  rw [e]
  exact (add_le_add (sub_le_sub_right (mul_le_mul_of_nonneg_left bound p0.le) p) le_rfl).trans
    (mul_log_div_sub_add_le_binaryKL p1 q1)

theorem sq_div_two_mul_le_binaryKL (q0 : 0 < q) (q1 : q < 1) (p0 : 0 ≤ p) (le : p ≤ q) :
    (p - q) ^ 2 / (2 * q) ≤ binaryKL p q := by
  have := q0.ne'
  refine le_trans ?_ (mul_log_div_sub_add_le_binaryKL (le.trans q1.le) q1)
  rcases p0.eq_or_lt with rfl | p0
  · rw [zero_mul, div_le_iff₀ (mul_pos two_pos q0)]
    linarith [sq_nonneg q]
  have := p0.ne'
  have bound := Real.sub_inv_div_two_le_log (div_pos p0 q0) ((div_le_one q0).2 le)
  rw [inv_div] at bound
  rw [show (p - q) ^ 2 / (2 * q) = p * ((p / q - q / p) / 2) - p + q by field_simp; ring]
  exact add_le_add (sub_le_sub_right (mul_le_mul_of_nonneg_left bound p0.le) p) le_rfl

/-- If `r` lies between `p` and `q`, the divergence is at least the sum of the two legs. So it grows
as either end moves
away from the other. -/
theorem binaryKL_add_binaryKL_le (q0 : 0 < q) (q1 : q < 1) (r0 : 0 < r) (r1 : r < 1)
    (between : q ≤ r ∧ r ≤ p ∨ p ≤ r ∧ r ≤ q) : binaryKL p r + binaryKL r q ≤ binaryKL p q := by
  have zero := binaryKL_self r
  have key : 0 ≤ (p - r) * (log r - log q + (log (1 - q) - log (1 - r))) := by
    rcases between with ⟨h, h'⟩ | ⟨h', h⟩
    · exact mul_nonneg (sub_nonneg.2 h') (by
        linarith [log_le_log q0 h, log_le_log (sub_pos.2 r1) (sub_le_sub_left h 1)])
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h')
        (by linarith [log_le_log r0 h, log_le_log (sub_pos.2 q1) (sub_le_sub_left h 1)])
  simp only [binaryKL_eq_sub_binaryEntropy _ q0 q1, binaryKL_eq_sub_binaryEntropy _ r0 r1] at zero ⊢
  linarith

end Cslib.CryptoNotes
