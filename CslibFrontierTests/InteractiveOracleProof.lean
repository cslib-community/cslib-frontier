/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.IOP

/-! # Interactive oracle proofs

Checked boundary witnesses for `InteractiveOracleProof.proverOracle` and
`InteractiveOracleProof.acceptProb` (premature reads, persistence across rounds, exponential binary
proof lengths, proof truncation, challenge padding, and round-count rejection).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.InteractiveOracleProof

open Cslib Cslib.Complexity Cslib.Probability
open Cslib.Complexity.InteractiveOracleProof

private noncomputable def prover : Prover Unit where
  State := Bool
  init := false
  respond _ seen := PMF.pure (if seen then [false, true] else [true], true)

private def verifier : FunctionOracleComp Request Bool := do
  let premature ← ProbOracleComp.query (.read, encAddress { round := 0, pos := 0 })
  let first ← ProbOracleComp.query (.challenge, [])
  let second ← ProbOracleComp.query (.challenge, [])
  let oldProof ← ProbOracleComp.query (.read, encAddress { round := 0, pos := 0 })
  let newProof ← ProbOracleComp.query (.read, encAddress { round := 1, pos := 1 })
  pure (premature == [false] && first.isEmpty && second.isEmpty &&
    oldProof == [true] && newProof == [true])

/-- Queries return a bit only after commitment. The first word survives the second round. -/
example :
    InteractiveOracleProof.acceptProb
        [{ challengeLength := 0, proofLength := 1 },
          { challengeLength := 0, proofLength := 2 ^ 100 }]
        verifier prover = 1 := by
  simp only [InteractiveOracleProof.acceptProb, verifier, Prover.run_bind, Prover.run_pure,
    Prover.run_query, proverOracle, prover, StateT.run, PMF.pure_bind, PMF.pure_map,
    decodeAddress_encAddress]
  change PMF.pure true true = 1
  exact PMF.pure_apply_self _

/-- Ending with fewer rounds than prescribed by the shape rejects even if the verifier outputs
`true`. -/
example :
    InteractiveOracleProof.acceptProb [{ challengeLength := 0, proofLength := 1 }]
        (pure true) prover = 0 := by
  simp only [InteractiveOracleProof.acceptProb, Prover.run_pure, proverOracle, PMF.pure_map,
    List.length_nil, List.length_singleton, Nat.zero_ne_one, decide_false, Bool.and_false]
  exact PMF.pure_apply_of_ne _ _ (by decide)

/-- Ending with more rounds than prescribed by the shape rejects even if the verifier outputs
`true`. -/
example :
    InteractiveOracleProof.acceptProb [{ challengeLength := 0, proofLength := 1 }]
      (do
        let _ ← ProbOracleComp.query (.challenge, [])
        let _ ← ProbOracleComp.query (.challenge, [])
        pure true)
      prover = 0 := by
  simp only [InteractiveOracleProof.acceptProb, Prover.run_bind, Prover.run_pure,
    Prover.run_query, proverOracle, prover, StateT.run, PMF.pure_bind, PMF.pure_map,
    List.nil_append, List.cons_append, List.length_cons, List.length_nil, Bool.true_and]
  exact PMF.pure_apply_of_ne _ _ (by decide)

/-- Reading at or past the prescribed proof length returns `false` even when the prover committed
a longer word. -/
example :
    InteractiveOracleProof.acceptProb [{ challengeLength := 0, proofLength := 1 }]
      (do
        let _ ← ProbOracleComp.query (.challenge, [])
        let inRange ← ProbOracleComp.query (.read, encAddress { round := 0, pos := 0 })
        let pastEnd ← ProbOracleComp.query (.read, encAddress { round := 0, pos := 1 })
        pure (inRange == [true] && pastEnd == [false]))
      (Prover.const [true, true]) = 1 := by
  simp only [InteractiveOracleProof.acceptProb, Prover.run_bind, Prover.run_pure,
    Prover.run_query, proverOracle, Prover.const, Prover.stateless, StateT.run, PMF.pure_bind,
    PMF.pure_map, decodeAddress_encAddress]
  change PMF.pure true true = 1
  exact PMF.pure_apply_self _

/-- A short challenge is padded with `false` to the round's prescribed challenge length before
reaching the prover. -/
example :
    InteractiveOracleProof.acceptProb [{ challengeLength := 2, proofLength := 1 }]
      (do
        let _ ← ProbOracleComp.query (.challenge, [true])
        let bit ← ProbOracleComp.query (.read, encAddress { round := 0, pos := 0 })
        pure (bit == [true]))
      ⟨Unit, (), fun q s => PMF.pure ([decide (q.2 = [true, false])], s)⟩ = 1 := by
  simp only [InteractiveOracleProof.acceptProb, Prover.run_bind, Prover.run_pure,
    Prover.run_query, proverOracle, StateT.run, PMF.pure_bind, PMF.pure_map,
    decodeAddress_encAddress]
  change PMF.pure true true = 1
  exact PMF.pure_apply_self _

end CslibFrontierTests.InteractiveOracleProof
