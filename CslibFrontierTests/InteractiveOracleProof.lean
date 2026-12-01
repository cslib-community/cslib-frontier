/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.IOP
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.Reduction

/-! # Interactive oracle proofs

Checked boundary witnesses for `InteractiveOracleProof.proverOracle` and
`InteractiveOracleProof.acceptProb` (premature reads, persistence across rounds, exponential binary
proof lengths, proof truncation, challenge padding, and round-count rejection) and checked clients
of `PromiseNP_subset_PromiseIOP` and `NP_subset_IOP`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.InteractiveOracleProof

open Cslib Cslib.Complexity Cslib.Probability Turing.MultiTapeTM
open Cslib.Complexity.InteractiveOracleProof

private noncomputable def prover : Prover Unit where
  State := Bool
  init := false
  respond _ seen := PMF.pure (if seen then [false, true] else [true], true)

private def verifier : WordOracleComp Request Bool := do
  let premature ← ProbOracleComp.query (.read, encAddress (0, 0))
  let first ← ProbOracleComp.query (.challenge, [])
  let second ← ProbOracleComp.query (.challenge, [])
  let oldProof ← ProbOracleComp.query (.read, encAddress (0, 0))
  let newProof ← ProbOracleComp.query (.read, encAddress (1, 1))
  pure (premature == [false] && first.isEmpty && second.isEmpty &&
    oldProof == [true] && newProof == [true])

/-- Queries return a bit only after commitment. The first word survives the second round. -/
example : InteractiveOracleProof.acceptProb [(0, 1), (0, 2 ^ 100)] verifier prover = 1 := by
  simp only [InteractiveOracleProof.acceptProb, verifier, Prover.run_bind, Prover.run_pure,
    Prover.run_query, proverOracle, prover, StateT.run, PMF.pure_bind, PMF.pure_map,
    decodeAddress_encAddress]
  change PMF.pure true true = 1
  exact PMF.pure_apply_self _

/-- Ending with fewer rounds than prescribed by the shape rejects even if the verifier outputs
`true`. -/
example : InteractiveOracleProof.acceptProb [(0, 1)] (pure true) prover = 0 := by
  simp only [InteractiveOracleProof.acceptProb, Prover.run_pure, proverOracle, PMF.pure_map,
    List.length_nil, List.length_singleton, Nat.zero_ne_one, decide_false, Bool.and_false]
  exact PMF.pure_apply_of_ne _ _ (by decide)

/-- Ending with more rounds than prescribed by the shape rejects even if the verifier outputs
`true`. -/
example : InteractiveOracleProof.acceptProb [(0, 1)] verifier prover = 0 := by
  simp only [InteractiveOracleProof.acceptProb, verifier, Prover.run_bind, Prover.run_pure,
    Prover.run_query, proverOracle, prover, StateT.run, PMF.pure_bind, PMF.pure_map,
    decodeAddress_encAddress]
  change PMF.pure false true = 0
  exact PMF.pure_apply_of_ne _ _ (by decide)

/-- Reading at or past the prescribed proof length returns `false` even when the prover committed
a longer word. -/
example :
    InteractiveOracleProof.acceptProb [(0, 1)]
      (do
        let _ ← ProbOracleComp.query (.challenge, [])
        let inRange ← ProbOracleComp.query (.read, encAddress (0, 0))
        let pastEnd ← ProbOracleComp.query (.read, encAddress (0, 1))
        pure (inRange == [true] && pastEnd == [false]))
      (Prover.const [true, true]) = 1 := by
  simp only [InteractiveOracleProof.acceptProb, Prover.run_bind, Prover.run_pure,
    Prover.run_query, proverOracle, Prover.const, StateT.run, PMF.pure_bind, PMF.pure_map,
    decodeAddress_encAddress]
  change PMF.pure true true = 1
  exact PMF.pure_apply_self _

/-- A short challenge is padded with `false` to the round's prescribed challenge length before
reaching the prover. -/
example :
    InteractiveOracleProof.acceptProb [(2, 1)]
      (do
        let _ ← ProbOracleComp.query (.challenge, [true])
        let bit ← ProbOracleComp.query (.read, encAddress (0, 0))
        pure (bit == [true]))
      ⟨Unit, (), fun q s => PMF.pure ([decide (q.2 = [true, false])], s)⟩ = 1 := by
  simp only [InteractiveOracleProof.acceptProb, Prover.run_bind, Prover.run_pure,
    Prover.run_query, proverOracle, StateT.run, PMF.pure_bind, PMF.pure_map,
    decodeAddress_encAddress]
  change PMF.pure true true = 1
  exact PMF.pure_apply_self _

/-- `NP ⊆ IOP` puts `SAT` in `IOP`. -/
example : SAT ∈ IOP encCNF := NP_subset_IOP SAT.mem_NP

/-- `PromiseNP ⊆ PromiseIOP` composes with `PromiseP ⊆ PromiseNP`. -/
example {α : Type} (enc : α ↪ List Bool) : PromiseP enc ⊆ PromiseIOP enc :=
  (promiseClass_mono P_subset_NP).trans PromiseNP_subset_PromiseIOP

end CslibFrontierTests.InteractiveOracleProof
