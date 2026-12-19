/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.Approximation.Wrapper.Basic
public import CslibFrontier.GameTheory.Mechanism.Approximation.Wrapper.Ksm
public import CslibFrontier.GameTheory.Mechanism.Approximation.Wrapper.LocalApprox
public import CslibFrontier.GameTheory.Mechanism.Approximation.Wrapper.OneCa
import CslibFrontier.GameTheory.Mechanism.Approximation.Wrapper.Internal

/-!
# Undominated-Strategy Implementation and Iterative Wrapper Mechanisms

Formalizes Section 12.5 of [Lavi2007] (pp. 321–327, based on Babaioff, Lavi, and Pavlov 2006)
across focused submodules re-exported here:

* `Wrapper.Basic`: single-value players, optimal social welfare, wrapper execution, dominance and
  implementation predicates, and structural wrapper properties (Definitions 12.35–12.37, 12.39,
  12.42, 12.48).
* `Wrapper.LocalApprox`: feasibility of proper runs and local-to-global reductions (Claims 12.44 &
  12.50, Lemma 12.49).
* `Wrapper.Ksm`: `KSM-PROC`, Proposition 12.41, Claim 12.43, and the Theorem 12.45 game-theoretic
  step.
* `Wrapper.OneCa`: `1-CA-PROC`, Lemma 12.47, the Theorem 12.51 very-weak-dominance step, and the
  unit-value impossibility theorem separating `IsUndominatedImpl` from
  `IsVeryWeaklyDominatedClassImpl`.

Genuine strict-weak-dominance implementation for `1-CA-PROC` and machine-model polynomial running
time / dominance transitions (Definition 12.35, Theorems 12.45 & 12.51) remain open under `#7789`.

## References

* [R. Lavi, *Computationally Efficient Approximation Mechanisms*, Chapter 12, §12.5,
  pp. 321–327][Lavi2007]
-/

public section

namespace Cslib.GameTheory.Mechanism.Wrapper

/-- **Lemma 12.38** ([Lavi2007], §12.5, p. 323): if `P` is proper along `σ` and every player's bid
never exceeds `v_max`, then the iterative wrapper terminates in at most
`2 * Nat.log 2 ⌊v_max⌋₊ + 1` iterations. -/
theorem WrapperProc.termRound_le_of_isProperOn {N M Strat : Type*} [Fintype N] [DecidableEq N]
    {P : WrapperProc N M Strat} {σ : N → Strat} {v_max : ℝ} (hproper : P.IsProperOn σ)
    (hbound : ∀ j i, ((wrapperState P σ j).val i : ℝ) ≤ v_max) :
    Terminates P σ ∧ termRound P σ ≤ 2 * Nat.log 2 ⌊v_max⌋₊ + 1 :=
  Internal.termRound_le_of_isProperOn_aux hproper hbound

end Cslib.GameTheory.Mechanism.Wrapper
