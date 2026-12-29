/-
Copyright (c) 2026 Gabriel Larotonda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Larotonda
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.WinternitzKeyed

/-!
# Keyed Winternitz Tests

Checked clients of `CslibFrontier.Crypto.Computational.WinternitzKeyed`: the three parameter
families at small and at standard sizes, the law of the random level at three and four steps, the
two bundled fields of the one-wayness hypothesis that hold for every length-preserving
polynomial-time `H`, and the security theorems applied with no hypothesis beyond their own.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.WinternitzKeyed

-- This regression module checks ordinary imports and exports no test fixtures.

open Cslib Cslib.Crypto Cslib.Crypto.WinternitzKeyed Turing.MultiTapeTM

section ParamsTests

/-- `const 1` at `n = 3`: one step per chain, three message digits and three checksum digits. -/
example : ((Params.const 1 le_rfl).d 3, (Params.const 1 le_rfl).len 3) = (1, 6) := rfl

/-- `base 4` at `n = 256`: 15 steps, 64 message digits and 64 checksum digits. -/
example : ((Params.base 4 (by decide)).d 256, (Params.base 4 (by decide)).n0 256,
    (Params.base 4 (by decide)).n1 256, (Params.base 4 (by decide)).len 256) =
    (15, 64, 64, 128) := by decide

/-- `baseShort 4` at `n = 256`: the checksum takes `⌈log₁₆ 960⌉ + 1 = 4` digits, 68 chains in
all. -/
example : ((Params.baseShort 4 (by decide)).n0 256, (Params.baseShort 4 (by decide)).n1 256,
    (Params.baseShort 4 (by decide)).len 256) = (64, 4, 68) := by decide

/-- `baseShort 1` at `n = 256`: `⌈log₂ 256⌉ + 1 = 9` checksum digits, 265 chains in all. -/
example : (Params.baseShort 1 le_rfl).len 256 = 265 := by decide

/-- At `n = 0` there are no message digits. -/
example : (Params.base 4 (by decide)).n0 0 = 0 := by decide

end ParamsTests

section LevelTests

/-- Three steps per chain: four coin outcomes for three levels, so the random level is not
uniform. The levels `0`, `1`, `2` have probabilities `1/4`, `1/4`, `1/2`. -/
example : (ProbComp.eval (sampleLevel 3) 0).toNNReal = 1 / 4 ∧
    (ProbComp.eval (sampleLevel 3) 1).toNNReal = 1 / 4 ∧
    (ProbComp.eval (sampleLevel 3) 2).toNNReal = 1 / 2 := by
  have h : Probability.dyadicSize (3 - 1) = 4 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [eval_sampleLevel_of_lt (by decide), h]; norm_num
  · rw [eval_sampleLevel_of_lt (by decide), h]; norm_num
  · have h2 := eval_sampleLevel_top 3
    rw [h] at h2
    norm_num at h2 ⊢
    exact h2

/-- Four steps per chain, a power of two: every level has probability `1/4`. -/
example (c : ℕ) (hc : c < 4) : (ProbComp.eval (sampleLevel 4) c).toNNReal = 1 / 4 := by
  simpa using eval_sampleLevel_two_pow (k := 1) (c := c) (by omega)

end LevelTests

section HypothesisTests

variable {H : List Bool → List Bool → List Bool}

/-- The `supported` field of the one-wayness hypothesis of `oneTimeEUFCMA` holds for every
length-preserving `H`. -/
example (hlen : ∀ k x, (H k x).length = x.length) (P : Params) :
    ∀ n, ∀ w ∈ (ProbComp.eval (chainSourceMix H P n)).support, stepValid n w = true :=
  fun n w hw => stepValid_of_mem_support_chainSourceMix hlen P n w hw

/-- The same at a fixed level, for the hypotheses of `oneTimeEUFCMA_of_levels`. -/
example (hlen : ∀ k x, (H k x).length = x.length) (c : ℕ) :
    ∀ n, ∀ w ∈ (ProbComp.eval (chainSource H c n)).support, stepValid n w = true :=
  fun n w hw => stepValid_of_mem_support_chainSource hlen c n w hw

/-- The `polyTime` field holds for every polynomial-time `H`. -/
example (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
    (encProd encBits encBits) encBits) : ComputableInPolyTime (stepFn H) encBits encBits :=
  computableInPolyTime_stepFn hH

end HypothesisTests

section TheoremTests

variable {H : List Bool → List Bool → List Bool}

/-- One step per chain: the only level is `0`, and the challenge is `H k x` for a uniform `x`. -/
example (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, (H k x).length = x.length)
    (hOW : OneWayFrom (stepFn H) stepValid (chainSource H 0))
    (hCR : CollisionResistantOn H crValid) :
    (scheme H (Params.const 1 le_rfl) hH hlen).OneTimeEUFCMA :=
  oneTimeEUFCMA_const le_rfl hH hlen (fun c hc => by
    obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
    exact hOW) hCR

/-- Base 16 with the short checksum: 15 levels. -/
example (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, (H k x).length = x.length)
    (hOW : ∀ c < 15, OneWayFrom (stepFn H) stepValid (chainSource H c))
    (hCR : CollisionResistantOn H crValid) :
    (scheme H (Params.baseShort 4 (by decide)) hH hlen).OneTimeEUFCMA :=
  oneTimeEUFCMA_of_levels (fun _ => rfl) hH hlen hOW hCR

/-- The main theorem at base 16, from one-wayness at a random level. -/
example (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, (H k x).length = x.length)
    (hOW : OneWayFrom (stepFn H) stepValid (chainSourceMix H (Params.baseShort 4 (by decide))))
    (hCR : CollisionResistantOn H crValid) :
    (scheme H (Params.baseShort 4 (by decide)) hH hlen).OneTimeEUFCMA :=
  oneTimeEUFCMA hH hlen hOW hCR

end TheoremTests

end CslibFrontierTests.Crypto.WinternitzKeyed
