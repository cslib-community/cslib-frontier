/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiscreteLog
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete Attacks for Discrete Logarithms

Explicit zero-guessing attack `PrimeOrderGroupFamily.dlogZeroGuesser` for
`CslibFrontier/Crypto/Computational/DiscreteLog.lean`:

* `dlogZeroGuesser` is uniform strict PPT (`isPPTOn_dlogZeroGuesser`) and succeeds in
  `F.discreteLogGame setup` with probability at least `(M : ℝ≥0)⁻¹` whenever every group in
  `(setup n).support` has order at most `M` (`inv_le_succProbability_discreteLogGame_zeroGuesser`,
  exact `(F.order d : ℝ≥0)⁻¹` on point setup `PMF.pure d`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.dlogZeroGuesser`: constant discrete-logarithm guesser
  outputting `[]` (`0 : ZMod q`).

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_dlogZeroGuesser`: uniform strict PPT certificate.
* `Cslib.Crypto.PrimeOrderGroupFamily.inv_le_succProbability_discreteLogGame_zeroGuesser`:
  `(M : ℝ≥0)⁻¹` guessing lower bound on `discreteLogGame`.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

/-- Constant discrete-logarithm guesser outputting `[]` (representing `0 : ZMod q`). -/
@[expose] def dlogZeroGuesser (_ : ℕ) (_ : F.Desc × List Bool) : ProbComp (List Bool) :=
  pure []

/-- `F.dlogZeroGuesser` is uniform strict PPT. -/
theorem isPPTOn_dlogZeroGuesser :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun input => F.dlogZeroGuesser input.1 input.2) :=
  (ComputableInPolyTime.const ([] : List Bool)).isPPTOn

/-- Across any setup producing groups of order at most `M`, `F.dlogZeroGuesser` wins
`F.discreteLogGame setup` with probability at least `(M : ℝ≥0)⁻¹` (and exact `(F.order d : ℝ≥0)⁻¹`
on point setup `PMF.pure d`). -/
theorem inv_le_succProbability_discreteLogGame_zeroGuesser (setup : ℕ → PMF F.Desc)
    {n M : ℕ} (hM : ∀ d ∈ (setup n).support, F.order d ≤ M) :
    (M : ℝ≥0)⁻¹ ≤ Game.succProbability (F.discreteLogGame setup F.dlogZeroGuesser n) := by
  classical
  have hle : (M : ℝ≥0∞)⁻¹ ≤ (F.discreteLogGame setup F.dlogZeroGuesser n) true := by
    simp only [discreteLogGame, dlogZeroGuesser, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      ProbComp.eval_pure, PMF.pure_bind]
    refine Probability.PMF.le_bind_apply_on_support _ fun d hd => ?_
    simp only [show (ofBits [] : ZMod (F.order d)) = 0 from Nat.cast_zero, PMF.bind_apply]
    rw [tsum_eq_single (0 : ZMod (F.order d)) fun α hα => by simp [Ne.symm hα]]
    simpa [PMF.uniformOfFintype_apply, ZMod.card] using
      ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hM d hd))
  rw [← ENNReal.toNNReal_natCast M, ← ENNReal.toNNReal_inv, Game.succProbability]
  exact ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) hle

end Cslib.Crypto.PrimeOrderGroupFamily
