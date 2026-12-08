/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: local-only (test suite)

-- The cache-hit and malformed-message fixtures seed pmac0OuterHandler's private cache.
import all CslibFrontier.Crypto.Primitives.PRF.PMAC0.OuterReduction
import CslibFrontier.Languages.Probabilistic.Simulation

set_option linter.privateModule false

/-!
# Tests for the PMAC0 outer reduction

The outer handler reuses a cached tagged block and caps the outer reply. A malformed
message leaves the cache intact and issues no challenger query. The public reduction
answers two copies of a valid request with the same digest when the outer oracle echoes it.
-/

namespace Cslib.Crypto.PRF.Tests

open Cslib.Probability

private def cachedFirstBlock : List (List Bool × List Bool) :=
  [([false, false, true, false, false], [true])]

example :
    (pmac0OuterHandler 5 2 3 1 1 ((), [true, false, false])).run cachedFirstBlock =
      (fun reply => (reply.take 1, cachedFirstBlock)) <$> ProbOracleComp.query ((), [true]) := by
  rfl

example :
    (pmac0OuterHandler 5 2 3 1 1 ((), [true])).run cachedFirstBlock =
      pure ([], cachedFirstBlock) := by
  rfl

private def repeatedValidMessage : OracleDistinguisher := fun _ _ => do
  let first ← ProbOracleComp.query ((), [false])
  let second ← ProbOracleComp.query ((), [false])
  return first == second

example :
    ProbComp.eval ((pmac0OuterReduction (fun _ => 2) (fun _ => 1) (fun _ => 1)
      (fun _ => 1) (fun _ => 1) repeatedValidMessage 1 []).run (fun q => pure q.2)) =
      PMF.pure true := by
  let echo : Unit × List Bool → ProbComp (List Bool) := fun q => pure q.2
  change ProbComp.eval ((pmac0OuterReduction (fun _ => 2) (fun _ => 1) (fun _ => 1)
    (fun _ => 1) (fun _ => 1) repeatedValidMessage 1 []).run echo) = _
  have hrun : IsMonadHom (WordOracleComp Unit) ProbComp (fun {_} A => A.run echo) :=
    .mk' (fun a => ProbOracleComp.run_pure a echo)
      (fun A next => ProbOracleComp.run_bind A next echo)
  simp only [pmac0OuterReduction, ProbOracleComp.run_map]
  rw [OracleComp.map_run_interpret hrun]
  simp only [repeatedValidMessage, ProbOracleComp.query, OracleComp.run_interpret_bind,
    OracleComp.run_interpret_query, OracleComp.run_interpret_pure, OracleComp.sumHandler]
  have hword : pmac0MessageWordValid 2 1 1 [false] = true := by decide
  simp only [pmac0OuterHandler, StateT.run, hword, ite_true, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ProbOracleComp.run_map, ProbOracleComp.run_query, echo, map_pure]
  let digest (bits : List Bool) := List.zipWith Bool.xor [false] (bits.take 1)
  let cache (bits : List Bool) := [([false, false], bits)]
  have hmiss : pmac0SampledDigest 1 1 1 [false] [] =
      (fun bits => (digest bits, cache bits)) <$> BitString.sampleList 1 := by
    rfl
  have hhit (bits : List Bool) : pmac0SampledDigest 1 1 1 [false] (cache bits) =
      pure (digest bits, cache bits) := by
    rfl
  simp only [hmiss, bind_map_left, bind_assoc, pure_bind, hhit, beq_self_eq_true,
    map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]

end Cslib.Crypto.PRF.Tests
