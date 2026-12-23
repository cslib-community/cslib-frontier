/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.CryptoNotes.Probability.Definitions
import CslibFrontier.Foundations.CryptoNotes.Probability.Events
import CslibFrontier.Foundations.CryptoNotes.Probability.Product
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
theorem coin_eq_clamp (p : ℝ) : coin p = coin (max 0 (min 1 p)) := Law.ext' fun φ => by
  rw [ex_coin (le_max_left _ _) (by simp), coin, Law.ex_ofFinset]
  simp

theorem mass_coin (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) : (coin p).mass b = if b then p else 1 - p :=
    by
  cases b <;> simp [Law.mass, Law.pr, ex_coin h0 h1]
theorem pr_coin (h0 : 0 ≤ p) (h1 : p ≤ 1) : (coin p).pr (· = true) = p := mass_coin h0 h1 true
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

theorem ex_bernoulliBit (h0 : 0 ≤ p) (h1 : p ≤ 1) (φ : ZMod 2 → ℝ) : (bernoulliBit p).ex φ = p * φ 1
    + (1 - p) * φ 0 :=
  ex_coin h0 h1 _
theorem mass_bernoulliBit (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : ZMod 2) :
    (bernoulliBit p).mass b = if b = 1 then p else 1 - p := by
  have ne : (0 : ZMod 2) ≠ 1 := by decide
  rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) b with rfl | rfl <;>
    simp [Law.mass, Law.pr, ex_bernoulliBit h0 h1, ne, ne.symm]
theorem Law.map_eq_bernoulliBit (μ : Law α) (X : α → ZMod 2) : μ.map X
    = bernoulliBit (μ.pr (X · = 1)) := by
  have h := μ.map_eq_coin fun a => decide (X a = 1)
  simp only [decide_eq_true_eq] at h
  rw [bernoulliBit, ← h, Law.map_map]
  exact μ.map_congr fun a => (by decide : ∀ b : ZMod 2, b = if decide (b = 1) then 1 else 0) (X a)
theorem bernoulliBit_half : bernoulliBit (1 / 2) = unif (ZMod 2) := Law.ext' fun φ => by
  rw [ex_bernoulliBit (by norm_num) (by norm_num), ex_unif_F2]
  ring

theorem mass_bernoulli [Fintype ι] (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : ι → ZMod 2) :
    (bernoulliBits ι p).mass x = ∏ i, if x i = 1 then p else 1 - p := by
  simp only [bernoulliBits, Law.mass_pi, mass_bernoulliBit h0 h1]
theorem bernoulli_half [Finite ι] : bernoulliBits ι (1 / 2) = unif (ι → ZMod 2) := by
  rw [bernoulliBits, bernoulliBit_half, unif_fun]
theorem law_eq_bernoulli {Ω : Type*} [Finite ι] [Finite Ω] [Nonempty Ω] {X : Ω → ZMod 2}
    (h : ((unif Ω).pr fun ω =>
        X ω = 1) = p) : (law fun (c : ι → Ω) i => X (c i)) = bernoulliBits ι p := by
  rw [law_pi_eq_pi fun _ : ι => X, bernoulliBits, ← h, ← Law.map_eq_bernoulliBit]
  rfl

end Cslib.CryptoNotes
