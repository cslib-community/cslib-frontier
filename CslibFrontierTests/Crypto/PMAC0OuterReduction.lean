/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: local-only (test suite)

import CslibFrontier.Crypto.Primitives.PRF.PMAC0.OuterReduction

set_option linter.privateModule false

/-!
# Tests for the PMAC0 outer reduction

The public run law gives equal echoed digests on two copies of a valid request.
-/

namespace Cslib.Crypto.PRF.Tests

open Cslib.Probability

private def repeatedValidMessage : OracleDistinguisher := fun _ _ => do
  let first ← ProbOracleComp.query ((), [false])
  let second ← ProbOracleComp.query ((), [false])
  return first == second

example :
    ProbComp.eval ((pmac0OuterReduction (fun _ => 2) (fun _ => 1) (fun _ => 1)
      (fun _ => 1) (fun _ => 1) repeatedValidMessage 1 []).run (fun q => pure q.2)) =
      PMF.pure true := by
  rw [run_pmac0OuterReduction]
  have hword : pmac0MessageWordValid 2 1 1 [false] = true := by decide
  simp only [repeatedValidMessage, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
    ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure, StateT.run_lift, hword,
    ite_true, map_pure]
  let sampledDigest :=
    (pmac0DigestQueries 1 1 1 [false]).runState
      (fun q => memoize (fun _ => BitString.sampleList 1) q.2)
  let digest (bits : List Bool) := List.zipWith Bool.xor [false] (bits.take 1)
  let cache (bits : List Bool) := [([false, false], bits)]
  have hmiss : sampledDigest.run [] =
      (fun bits => (digest bits, cache bits)) <$> BitString.sampleList 1 := by
    rfl
  have hhit (bits : List Bool) : sampledDigest.run (cache bits) =
      pure (digest bits, cache bits) := by
    rfl
  simp only [map_bind, bind_assoc, pure_bind, map_pure]
  change ProbComp.eval (do
    let first ← sampledDigest.run []
    let second ← sampledDigest.run first.2
    pure (first.1.take 1 == second.1.take 1)) = _
  simp only [hmiss, bind_map_left, hhit, pure_bind, beq_self_eq_true,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]

end Cslib.Crypto.PRF.Tests
