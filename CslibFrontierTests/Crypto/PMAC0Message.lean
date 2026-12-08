/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: local-only (test suite)

import CslibFrontier.Crypto.Primitives.PRF.PMAC0.InnerSwitch

set_option linter.privateModule false

/-!
# Tests for the PMAC0 message domain and digest

Check the width-zero encoding and the empty and full messages modulo five. A partial block,
an out-of-range block and a message exceeding the cap are rejected. For two blocks,
the digest XORs distinct replies from the two positions. The digest itself disregards
excess and partial blocks, which the fixed-table fixtures exercise.
The reduction caps a two-bit outer reply at one bit after a valid query.
The real-game fixture checks that the capped reply has the expected length
exactly when the message passes validation. At modulus zero, changing the inner
evaluator leaves the real game unchanged. The real-game equality also admits an inner
function that returns a short word on unused encodings.
-/

namespace Cslib.Crypto.PRF.Tests

open Cslib.Probability

example : pmac0MessageWordValid 5 2 3 [] = true := by decide

example : pmac0MessageWordValid 1 2 0 [] = true :=
  (pmac0MessageWordValid_iff (p := 1) (ℓ := 2) (width := 0) (by decide)).2
    ⟨[0], by decide, rfl⟩

example : pmac0MessageWord 3 ([4, 1] : List (ZMod 5)) =
    [true, false, false, false, false, true] := by decide

example : pmac0MessageWordValid 5 2 3 [true, false, false, false, false, true] = true := by decide

example : pmac0MessageWordValid 5 2 3 [true, false, false, false] = false := by decide

example : pmac0MessageWordValid 5 2 3 [true, false, false, true, false, true] = false := by decide

example : pmac0MessageWordValid 5 1 3 [true, false, false, false, false, true] = false := by decide

-- The first bit of the padded unary tag is false at position zero and true at position one.
example :
    (pmac0DigestQueries 2 3 1 [true, false, false, false, false, true]).run
      (fun query => pure [query.2.headD false]) = pure [true] := by
  rfl

example :
    (pmac0DigestQueries 1 2 1 [true, false, false, true, true]).run
      (fun q => pure (randomFunctionOracle 3 (w := 1) (fun _ _ => true) q.2)) = pure [true] := by
  rfl

example :
    List.ofFn (pmac0DigestFromTable (digestWidth := 1) 1 2 (fun _ _ => true) [true]) =
      [false] := by
  decide

example (table : BitString 5 → BitString 1) :
    ProbComp.eval ((pmac0DigestReduction (fun _ => 5) (fun _ => 2) (fun _ => 3)
      (fun _ => 1) (fun _ => 1) (fun _ digest => false :: digest)
      (fun _ _ => (fun reply => reply == [false]) <$>
        ProbOracleComp.query ((), [true, false, false])) 3 []).run
        (fun q => pure (randomFunctionOracle 5 table q.2))) = PMF.pure true := by
  rw [run_pmac0DigestReduction_randomFunctionOracle]
  have hvalid : pmac0MessageWordValid 5 2 3 [true, false, false] = true := by decide
  have hconstant : (BitString.uniformList 3).map (fun _ => true) = PMF.pure true :=
    PMF.map_const _ true
  simp [hvalid, hconstant]

private def digestProbe (word : List Bool) : OracleDistinguisher := fun _ _ =>
  (fun reply => reply.length == 1) <$> ProbOracleComp.query ((), word)

example (word : List Bool) :
    ProbComp.eval (pmac0RealWordGame (fun _ => 5) (fun _ => 2) (fun _ => 3)
      (fun _ => 1) (fun _ => 1) (fun _ _ => [true]) (fun _ x => false :: x)
      (digestProbe word) 3) = PMF.pure (pmac0MessageWordValid 5 2 3 word) := by
  have hconstant (b : Bool) : (BitString.uniformList 3).map (fun _ => b) = PMF.pure b :=
    PMF.map_const _ b
  cases h : pmac0MessageWordValid 5 2 3 word <;>
    simp [pmac0RealWordGame, pmac0WordEval_eq_table, digestProbe, h, hconstant]

example (A : OracleDistinguisher) :
    let inner : List Bool → List Bool → List Bool := fun _ word =>
      if BitString.binaryValue word < 5 then [true] else []
    let outer : List Bool → List Bool → List Bool := fun _ digest => digest
    ProbComp.eval (hashThenPRFWordRealGame (pmac0MaskKeyWidth 5)
      (fun _ => pmac0TaggedWordValid 5 2 3)
      (pmac0MaskWordHash (fun _ => 5) (fun _ => 2) (fun _ => 3))
      inner (pmac0DigestReduction (fun _ => 5) (fun _ => 2) (fun _ => 3) (fun _ => 1)
        (fun _ => 1) outer A) 3) =
    ProbComp.eval (pmac0RealWordGame (fun _ => 5) (fun _ => 2) (fun _ => 3)
      (fun _ => 1) (fun _ => 1) inner outer A 3) := by
  intro inner outer
  refine eval_hashThenPRFWordRealGame_pmac0DigestReduction inner outer A 3 (by decide) ?_
  intro _ _ _ _ hresidue
  simp [inner, hresidue]

example (A : OracleDistinguisher) :
    ProbComp.eval (pmac0RealWordGame (fun _ => 0) (fun _ => 2) (fun _ => 3)
      (fun _ => 1) (fun _ => 1) (fun _ _ => [true]) (fun _ digest => digest) A 3) =
    ProbComp.eval (pmac0RealWordGame (fun _ => 0) (fun _ => 2) (fun _ => 3)
      (fun _ => 1) (fun _ => 1) (fun _ _ => []) (fun _ digest => digest) A 3) := by
  apply eval_pmac0RealWordGame_congr_inner _ _ _ (by decide)
  intro _ query _ _ hresidue
  exact ((Nat.not_lt_zero (BitString.binaryValue query)) hresidue).elim

end Cslib.Crypto.PRF.Tests
