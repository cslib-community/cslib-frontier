/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.CryptoNotes.Probability.Definitions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Entropy and divergences

Entropies and mutual information are in bits. Divergences are in nats; divide by `Real.log 2` for
bits.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

variable {Ω α β γ : Type*}

/-! ## Shannon entropy -/

namespace Law

/-! ## Min-entropy -/

end Law

/-! ## Divergences

`klDiv` and `chiSq` are real numbers, and have their usual values when `μ.support ⊆ ν.support`,
which is automatic
when `ν` is `unif α`. Otherwise the usual value is infinite, and the number here means nothing. So
an upper bound on
one of them has to be stated together with that inclusion, as in `KLAtMost` and `ChiSqAtMost`. -/

/-- The Kullback–Leibler divergence `D(μ ‖ ν)`, in nats, when `μ.support ⊆ ν.support`. -/
def klDiv (μ ν : Law α) : ℝ := μ.ex fun a => Real.log (μ.mass a / ν.mass a)

/-- `D(μ ‖ ν)` is finite, and at most `c` nats. -/
def KLAtMost (μ ν : Law α) (c : ℝ) : Prop := μ.support ⊆ ν.support ∧ klDiv μ ν ≤ c

/-- The divergence of a `p`-coin from a `q`-coin, in nats, for `0 ≤ p ≤ 1` and `0 < q < 1`. -/
def binaryKL (p q : ℝ) : ℝ := p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

end Cslib.CryptoNotes
