/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.CryptoNotes.Probability.Entropy.Definitions
import CslibFrontier.Foundations.CryptoNotes.Probability.Conditioning
import CslibFrontier.Foundations.CryptoNotes.Probability.Divergence.ChangeOfMeasure
import CslibFrontier.Foundations.CryptoNotes.Probability.Events
import CslibFrontier.Tactic.PositivityLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The chain rule for the divergence, in terms of conditional laws

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

open _root_.Real Law

variable {α β γ ι : Type*} {μ ν : Law α}

/-- The chain rule for two random variables. -/
theorem klDiv_map_pair (h : μ.support ⊆ ν.support) (X : α → β) (Y : α → γ) :
    klDiv (μ.map fun a => (X a, Y a)) (ν.map fun a => (X a, Y a)) = klDiv (μ.map X) (ν.map X) +
      (μ.map X).ex fun x => klDiv ((μ.cond (X · = x)).map Y) ((ν.cond (X · = x)).map Y) := by
  simp only [klDiv, ex_map _ Y]
  rw [ex_ex_cond, ex_map, ex_map, ← ex_add]
  refine μ.ex_congr_support fun a ha => ?_
  have p := pr_fiber_pos X ha
  have q := pr_fiber_pos X (h ha)
  have p' : 0 < μ.pr fun b => X b = X a ∧ Y b = Y a := pr_pos_iff.2 ⟨a, ha, rfl, rfl⟩
  simp only [mass_map, Prod.mk.injEq, pr_cond p, pr_cond q]
  rw [div_div_div_comm, log_div (div_pos p' (pr_pos_of_support_subset h p')).ne' (div_pos p q).ne']
  ring

end Cslib.CryptoNotes
