/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.CryptoNotes.Probability.Definitions
import CslibFrontier.Foundations.CryptoNotes.Probability.Events
import CslibFrontier.Foundations.CryptoNotes.Probability.Uniform
import CslibFrontier.Tactic.PositivityLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Biased coins

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

variable {α ι : Type*} {p : ℝ}

theorem ex_coin (h0 : 0 ≤ p) (h1 : p ≤ 1) (φ : Bool → ℝ) : (coin p).ex φ = p * φ true + (1 - p)
    * φ false := by
  rw [coin, Law.ex_ofFinset, min_eq_right h1, max_eq_right h0]
  simp
theorem mass_coin (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) : (coin p).mass b = if b then p else 1 - p :=
    by
  cases b <;> simp [Law.mass, Law.pr, ex_coin h0 h1]
/-- Every Boolean random variable is a coin. -/
theorem Law.map_eq_coin (μ : Law α) (X : α → Bool) : μ.map X = coin (μ.pr (X ·
    = true)) := Law.ext' fun φ => by
  rw [ex_coin (μ.pr_nonneg _) (μ.pr_le_one _), ← Law.ex_ite, Law.ex_map]
  exact μ.ex_congr fun a => by cases X a <;> rfl
@[simp] theorem coin_zero : coin 0 = Law.pure false := Law.ext' fun φ =>
    by simp [ex_coin le_rfl zero_le_one]
@[simp] theorem coin_one : coin 1 = Law.pure true := Law.ext' fun φ =>
    by simp [ex_coin zero_le_one le_rfl]
theorem coin_half : coin (1 / 2) = unif Bool := Law.ext' fun φ => by
  rw [ex_coin (by norm_num) (by norm_num), ex_unif_bool]
  ring

end Cslib.CryptoNotes
