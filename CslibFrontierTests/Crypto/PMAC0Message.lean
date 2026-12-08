/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: local-only (test suite)

import CslibFrontier.Crypto.Primitives.PRF.PMAC0.DigestReduction

set_option linter.privateModule false

/-!
# Tests for the PMAC0 message domain and digest

Check the empty message and a full two-block message modulo five. A partial block,
an out-of-range block and a message exceeding the cap are rejected. For two blocks,
the digest XORs distinct replies from the two positions. A batch with the empty message
and a full message has collision probability at most one quarter for two-bit table replies.
The inner-table reduction charges at most two calls per message and sends a one-bit reply
exactly on the accepted domain of the fixture.
-/

namespace Cslib.Crypto.PRF.Tests

open Cslib.Probability
open scoped NNReal

example : pmac0MessageWordValid 5 2 3 [] = true := by decide

example : pmac0MessageWordValid 5 2 3 [true, false, false, false, false, true] = true := by decide

example : pmac0MessageWordValid 5 2 3 [true, false, false, false] = false := by decide

example : pmac0MessageWordValid 5 2 3 [true, false, false, true, false, true] = false := by decide

example : pmac0MessageWordValid 5 1 3 [true, false, false, false, false, true] = false := by decide

-- The first bit of the padded unary tag is false at position zero and true at position one.
example :
    (pmac0DigestQueries 2 3 1 [true, false, false, false, false, true]).run
      (fun query => pure [query.2.headD false]) = pure [true] := by
  rfl

example (table : BitString 5 → BitString 1) :
    (pmac0DigestQueries 2 3 1 [true, false, false, false, false, true]).run
        (fun q => pure (randomFunctionOracle 5 table q.2)) =
      pure (List.ofFn (pmac0DigestFromTable 2 3 table
        [true, false, false, false, false, true])) := by
  apply run_pmac0DigestQueries_randomFunctionOracle (p := 5)
  decide

example :
    Game.succProbability (UHF.multiQueryGame (fun _ => pure ())
      (fun _ _ => pmac0MessageWordValid 5 2 3)
      (fun _ _ => pmac0DigestFromTable (digestWidth := 2) 2 3)
      (fun _ => pure [[], [true, false, false, false, false, true]]) 0) ≤ (1 / 4 : ℝ≥0) := by
  convert succProbability_multiQueryGame_pmac0DigestFromTable_le 5 2 3 2
    (pure [[], [true, false, false, false, false, true]]) (Q := 2) (by
      intro words hwords
      simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hwords
      subst words
      decide) using 1
  norm_num

private def digestProbe (word : List Bool) : OracleDistinguisher := fun _ _ =>
  (fun reply => reply.length == 1) <$> ProbOracleComp.query ((), word)

example (word : List Bool) :
    (pmac0DigestReduction (fun _ => 5) (fun _ => 2) (fun _ => 3) (fun _ => 1)
      (fun _ => 1) (fun _ x => x) (digestProbe word) 0 []).IsQueryBounded 2 := by
  exact isQueryBounded_pmac0DigestReduction _ _ _ _ _ _ (Q := 1)
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))

example (word : List Bool) (table : BitString 5 → BitString 1) :
    ProbComp.eval ((pmac0DigestReduction (fun _ => 5) (fun _ => 2) (fun _ => 3) (fun _ => 1)
      (fun _ => 1) (fun _ x => x) (digestProbe word) 0 []).run
        (fun q => pure (randomFunctionOracle 5 table q.2))) =
      PMF.pure (pmac0MessageWordValid 5 2 3 word) := by
  rw [run_pmac0DigestReduction_randomFunctionOracle]
  cases h : pmac0MessageWordValid 5 2 3 word <;> simp [digestProbe, h]

end Cslib.Crypto.PRF.Tests
