/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests of unified extensive-form bit-block games)

public import CslibFrontier.Computability.Complexity.Classes.GameShape

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Unified extensive-form bit-block games (`GameShape`) clients

Concrete witnesses exercising:
* `GameShape.evalNat`, `GameShape.evalRat` (maximizing and minimizing prover), and move-order
  sensitivity on matching-bit games;
* deterministic prover strategies (`GameShape.evalNatWithProver`);
* uniform-width padding boundaries (`GameShape.isPadded` accepting non-`false` prover padding while
  rejecting non-`false` verifier padding, and `GameShape.stripPad` extracting the active bits).
-/

public section

namespace CslibFrontierTests.GameShape

open Cslib Cslib.Complexity GameShape

/-- Payoff `1` when the first two bits match, `0` otherwise. -/
@[expose] def matchNat (t : List Bool) : ℕ :=
  if t.getD 0 false = t.getD 1 false then 1 else 0

/-- Rational version of `matchNat`. -/
@[expose] def matchRat (t : List Bool) : ℚ := (matchNat t : ℚ)

private theorem evalRat_matchBit_vp :
    evalRat true [(.verifier, 1), (.prover, 1)] matchRat = 1 := by
  have h : (evalNat [(.verifier, 1), (.prover, 1)] matchNat : ℚ) = 2 := by
    exact_mod_cast (by decide : evalNat [(.verifier, 1), (.prover, 1)] matchNat = 2)
  rw [evalNat_eq_two_pow_mul_evalRat] at h
  change (2 : ℚ) ^ verifierBits [(.verifier, 1), (.prover, 1)] *
    evalRat true [(.verifier, 1), (.prover, 1)] matchRat = 2 at h
  norm_num [verifierBits] at h ⊢
  linarith

/-- Order matters: `[V 1, P 1]` yields count `2` while `[P 1, V 1]` yields count `1`. -/
theorem evalNat_order_sensitive :
    evalNat [(.verifier, 1), (.prover, 1)] matchNat = 2 ∧
      evalNat [(.prover, 1), (.verifier, 1)] matchNat = 1 := by
  decide

/-- Minimizing vs maximizing rational value on `[V 1, P 1]`: a maximizing prover always matches
(`1`) while a minimizing prover always mismatches (`0`). -/
theorem evalRat_max_vs_min :
    evalRat true [(.verifier, 1), (.prover, 1)] matchRat = 1 ∧
      evalRat false [(.verifier, 1), (.prover, 1)] matchRat = 0 := by
  refine ⟨evalRat_matchBit_vp, ?_⟩
  rw [show matchRat = fun t => 1 - (1 - matchRat t) by funext t; ring, evalRat_one_sub]
  have hnot : evalRat true [(.verifier, 1), (.prover, 1)] (fun t => 1 - matchRat t) = 1 := by
    have h : (evalNat [(.verifier, 1), (.prover, 1)] (fun t => 1 - matchNat t) : ℚ) = 2 := by
      exact_mod_cast
        (by decide : evalNat [(.verifier, 1), (.prover, 1)] (fun t => 1 - matchNat t) = 2)
    rw [evalNat_eq_two_pow_mul_evalRat] at h
    have hcast : (fun t => ((1 - matchNat t : ℕ) : ℚ)) = fun t => 1 - matchRat t := by
      funext t
      dsimp only [matchRat, matchNat]
      split_ifs <;> norm_num
    rw [hcast] at h
    norm_num [verifierBits] at h ⊢
    linarith
  simp only [Bool.not_false, hnot]
  norm_num

/-- A concrete optimal strategy for `[V 1, P 1]` echoes the verifier's first bit, attaining `2`,
while the constant-`false` strategy attains only `1`. -/
theorem evalNatWithProver_strategies :
    evalNatWithProver (fun _ p => p) [(.verifier, 1), (.prover, 1)] 0 [] matchNat = 2 ∧
      evalNatWithProver (fun _ _ => [false]) [(.verifier, 1), (.prover, 1)] 0 [] matchNat = 1 := by
  decide

/-- Padding boundary witness: `isPadded` requires `false` in verifier padding bits while ignoring
prover padding bits, and `stripPad` recovers the unpadded active bits. -/
theorem isPadded_stripPad_boundary :
    isPadded 3 [(.verifier, 1), (.prover, 1)] [true, false, false, false, true, true] = true ∧
      isPadded 3 [(.verifier, 1), (.prover, 1)] [true, true, false, false, false, false] = false ∧
      stripPad 3 [(.verifier, 1), (.prover, 1)] [true, false, false, false, true, true] =
        [true, false] := by
  decide

end CslibFrontierTests.GameShape

end
