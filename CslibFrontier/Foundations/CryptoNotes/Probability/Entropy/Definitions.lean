/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.CryptoNotes.Probability.Definitions
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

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

/-- The binary entropy function, in bits, for `0 ≤ p ≤ 1`. It is `Real.binEntropy p / Real.log 2`.
-/
def binaryEntropy (p : ℝ) : ℝ := -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p)

namespace Law

/-- Shannon entropy. The entropy `H(X)` of a random variable is `(μ.map X).entropy`. -/
def entropy (μ : Law α) : ℝ := μ.ex fun a => -Real.logb 2 (μ.mass a)

/-- Conditional entropy, `H(X | Y) = H(X, Y) - H(Y)`. -/
def condEntropy (μ : Law Ω) (X : Ω → α) (Y : Ω → β) : ℝ := (μ.map fun ω =>
    (X ω, Y ω)).entropy - (μ.map Y).entropy

/-- Mutual information, `I(X; Y) = H(X) - H(X | Y)`. -/
def mutualInfo (μ : Law Ω) (X : Ω → α) (Y : Ω → β) : ℝ := (μ.map X).entropy - μ.condEntropy X Y

/-- Conditional mutual information, `I(X; Y | Z) = H(X | Z) - H(X | Y, Z)`. -/
def condMutualInfo (μ : Law Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : ℝ :=
  μ.condEntropy X Z - μ.condEntropy X fun ω => (Y ω, Z ω)

/-! ## Min-entropy -/

/-- The law has min-entropy at least `k`: no outcome has probability above `2⁻ᵏ`. -/
def HasMinEntropy (μ : Law α) (k : ℝ) : Prop := ∀ a, μ.mass a ≤ 2 ^ (-k)

/-- Min-entropy. -/
def minEntropy (μ : Law α) : ℝ := -Real.logb 2 (⨆ a, μ.mass a)

/-- The best probability of guessing `X` from `Y`. -/
def guessProb (μ : Law Ω) (X : Ω → α) (Y : Ω → β) : ℝ := ⨆ g : β → α, μ.pr fun ω => g (Y ω) = X ω

/-- The average min-entropy of `X` given `Y`, as defined by Dodis, Ostrovsky, Reyzin and Smith. -/
def condMinEntropy (μ : Law Ω) (X : Ω → α) (Y : Ω → β) : ℝ := -Real.logb 2 (μ.guessProb X Y)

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

/-- The χ² divergence, when `μ.support ⊆ ν.support`. The sum `∑ μ(a)² / ν(a)`, the exponential of
the Rényi divergence of
order 2, is `1 + chiSq μ ν`. -/
def chiSq (μ ν : Law α) : ℝ := ν.ex fun a => (μ.mass a / ν.mass a - 1) ^ 2

/-- The χ² divergence is finite, and at most `c`. -/
def ChiSqAtMost (μ ν : Law α) (c : ℝ) : Prop := μ.support ⊆ ν.support ∧ chiSq μ ν ≤ c

/-- The Bhattacharyya coefficient, or Hellinger affinity. -/
def bhattacharyya (μ ν : Law α) : ℝ := ∑ a ∈ μ.support, √(μ.mass a * ν.mass a)

/-- The squared Hellinger distance `½ ∑ (√μ(a) - √ν(a))²`, which lies in `[0, 1]`. -/
def hellingerSq (μ ν : Law α) : ℝ := 1 - bhattacharyya μ ν

end Cslib.CryptoNotes
