/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Init -- shake: keep
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Measurability.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Everyday inequalities

First- and second-order bounds on the exponential and the logarithm, what they give for `(1 ± x) ^
n` and for products,
and a few bounds on square roots.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

open _root_.Finset Filter Topology

namespace Real
open _root_.Real Cslib.CryptoNotes.Real

variable {x y : ℝ} {ι : Type*} {s : Finset ι} {f g : ι → ℝ}

/-! ## The exponential -/

/-! ## The logarithm -/

theorem log_le_sub_inv_div_two (hx : 1 ≤ x) : log x ≤ (x - x⁻¹) / 2 :=
  (self_le_sinh_iff.2 (log_nonneg hx)).trans (sinh_log (by linarith)).le

theorem sub_inv_div_two_le_log (h0 : 0 < x) (h1 : x ≤ 1) : (x - x⁻¹) / 2 ≤ log x := by
  have := log_le_sub_inv_div_two ((one_le_inv₀ h0).2 h1)
  rw [log_inv, inv_inv] at this
  linarith

/-! ## Products -/

/-! ## Powers of numbers near one -/

/-! ## Square roots -/

end Real

end Cslib.CryptoNotes
