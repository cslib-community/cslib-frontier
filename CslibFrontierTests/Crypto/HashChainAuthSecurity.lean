/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module

public import CslibFrontier.Crypto.Computational.HashChainAuth

/-!
# Tests for `Cslib.Crypto.HashChainAuth` computational security

Boundary and concrete reduction checks for `hashChainAuthGame`, `hashChainStateGame`, and
`hashChainInverter`:

* Zero chain depth gives success probability `0`.
* Replaying an adaptively revealed token step fails `hashChainFresh` (`succProbability = 0`), while
  claiming an unrevealed greater step against `f = id` succeeds with probability `1`.
* A collapsing non-permutation function `f x = [false]` breaks `hashChainAuthGame` at depth `3`
  with probability `1`, illustrating why `OneWayPermutation` is required.
* Fixed-state `hashChainStateGame` succeeds with probability `1` against `f = id` at `s = 1`,
  `d = 3`, `skip = 2`.
* Concrete evaluation of the reduction `hashChainInverter` on `f = id` at `n = 1`, `d = 2` matches
  `dyadicSize 2 = 4` weighting (`1 / 2` loss factor vs `1`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.HashChainAuthSecurity

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.HashChainAuth Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

/-! ### Zero-depth, replay, collapse, and concrete reduction checks -/

private def fixedStepForger (step : ℕ) : HashChainForger :=
  fun _ _ => return (step, [])

private def replayQueryForger (step : ℕ) : HashChainForger := fun _ _ => do
  let v ← ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), encUnary step)
  return (step, v)

private def stepAheadForger (qStep claimStep : ℕ) : HashChainForger := fun _ _ => do
  let v ← ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), encUnary qStep)
  return (claimStep, v)

private def falseForger (step : ℕ) : HashChainForger :=
  fun _ _ => return (step, [false])

/-- At depth `0`, even a valid-looking output cannot pass `verifySkip` (`0 < skip ≤ 0`). -/
example :
    Game.succProbability (ProbComp.eval
      (hashChainAuthGame id (fun _ => 0) (fixedStepForger 1) 1)) = 0 := by
  simp [hashChainAuthGame, fixedStepForger, initState, ProbOracleComp.runLogWith,
    ProbOracleComp.runState_pure, StateT.run_pure, verifySkip, Game.succProbability]

/-- Querying step `2` and replaying the revealed token for step `2` fails freshness (`= 0`). -/
example :
    Game.succProbability (ProbComp.eval
      (hashChainAuthGame id (fun _ => 3) (replayQueryForger 2) 1)) = 0 := by
  simp [hashChainAuthGame, replayQueryForger, initState, hashChainOracle, hashChainFresh,
    hashChainRequestStep, ProbOracleComp.runLogWith, ProbOracleComp.runState_query,
    ProbOracleComp.logOracle_run, verifySkip, otp, Game.succProbability, Decoder.unary]

/-- Querying step `1` on `id` and claiming unrevealed step `2` succeeds with probability `1`. -/
example :
    Game.succProbability (ProbComp.eval
      (hashChainAuthGame id (fun _ => 3) (stepAheadForger 1 2) 1)) = 1 := by
  simp [hashChainAuthGame, stepAheadForger, initState, hashChainOracle, hashChainFresh,
    hashChainRequestStep, ProbOracleComp.runLogWith, ProbOracleComp.runState_query,
    ProbOracleComp.logOracle_run, verifySkip, otp, Game.succProbability, Decoder.unary]

/-- On a collapsing non-permutation `f w = [false]`, returning `[false]` wins at depth `3` with
probability `1` without any oracle queries. -/
example :
    Game.succProbability (ProbComp.eval
      (hashChainAuthGame (fun _ : List Bool => [false]) (fun _ => 3) (falseForger 2) 1)) = 1 := by
  simp [hashChainAuthGame, falseForger, initState, hashChainFresh,
    ProbOracleComp.runLogWith, ProbOracleComp.runState_pure, StateT.run_pure,
    verifySkip, otp, Game.succProbability]

/-- In `hashChainStateGame`, returning the exact `st.current` token for `f = id` at `s = 1`,
`d = 3`, `skip = 2` passes `verifySkip` (`1 + 2 ≤ 3`) with probability `1`. -/
example :
    Game.succProbability (ProbComp.eval
      (hashChainStateGame id (fun _ => 3) (fun _ => 1) (fun _ st => return (2, st.current)) 1)) =
      1 := by
  simp [hashChainStateGame, verifySkip, otp, Game.succProbability]

/-- On `f = id` at `n = 1` and `d = 2`, the dyadic reduction hits `g ∈ {0, 1}` out of
`dyadicSize 2 = 4` slots and recovers `x` on `anchor = c`, giving inversion probability `1 / 2`. -/
example :
    Game.succProbability (ProbComp.eval
      (inversionGame id (hashChainInverter id (fun _ => 2) (fun _ anchor => return (2, anchor)))
        1)) = 1 / 2 := by
  have hdy : dyadicSize 2 = 4 := by decide
  have hsum (g : Fin (dyadicSize 2) → ENNReal) :
      (∑ a : Fin (dyadicSize 2), g a) = ∑ i : Fin 4, g (Fin.cast hdy.symm i) :=
    Fintype.sum_equiv (finCongr hdy) g (fun i => g (Fin.cast hdy.symm i)) fun _ => rfl
  simp only [inversionGame, inversionExperiment, hashChainInverter, ProbComp.eval_bind,
    ProbComp.eval_sampleDyadicIndex, BitString.eval_sampleList, BitString.uniformList_succ,
    BitString.uniformList_zero, PMF.bind_map, PMF.bind_bind, PMF.pure_bind,
    ProbComp.eval_pure, Game.succProbability, PMF.bind_apply, PMF.uniformOfFintype_apply,
    Fintype.card_bool, tsum_fintype, Fintype.sum_bool, Function.comp_apply,
    ProbOracleComp.runState_pure, StateT.run_pure]
  rw [hsum, hsum]
  suffices hsum_val :
      (2⁻¹ * (4⁻¹ + 4⁻¹) + 2⁻¹ * (4⁻¹ + 4⁻¹) : ENNReal).toNNReal = 1 / 2 by
    simpa [Fin.sum_univ_four, Fintype.card_fin, hdy] using hsum_val
  have h2 : (2 : ENNReal) = ((2 : ℝ≥0) : ENNReal) := rfl
  have h4 : (4 : ENNReal) = ((4 : ℝ≥0) : ENNReal) := rfl
  have hval : (2⁻¹ * (4⁻¹ + 4⁻¹) + 2⁻¹ * (4⁻¹ + 4⁻¹) : ENNReal) = ((1 / 2 : ℝ≥0) : ENNReal) := by
    rw [h2, h4]
    simp only [← ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0),
      ← ENNReal.coe_add, ← ENNReal.coe_mul]
    congr 1
    norm_num
  rw [hval, ENNReal.toNNReal_coe]

end CslibFrontierTests.Crypto.HashChainAuthSecurity
