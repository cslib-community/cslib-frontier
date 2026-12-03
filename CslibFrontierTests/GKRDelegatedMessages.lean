/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

-- This execution test unfolds the implementation of the framed message handler.
public import CslibFrontier.Computability.Interactive.GKR.DelegatedMessages
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import all CslibFrontier.Computability.Interactive.GKR.DelegatedMessages

/-! # Truncation and prover state at a delegated GKR query -/

public section

namespace CslibFrontierTests.GKRDelegatedMessages

open Cslib Cslib.Complexity Cslib.Probability Cslib.Interactive.GKR Turing.MultiTapeTM

/-- Each reply increments the state and supplies two message bits. -/
noncomputable abbrev ticking : Prover Unit where
  State := Nat
  init := 0
  respond _ s := PMF.pure ([true, false], s + 1)

/-- Both overlong replies advance the prover. Only the endorsement bit and the empty
child prefix reach the verifier. -/
theorem zero_reply_limit (q : LineEquation Unit) :
    ticking.run (LineEquation.withMessages (encFinEnum Unit)
      (fun _ => List.isEmpty <$> ProbOracleComp.query ((), [])) (fun _ => 0) q) 0 =
      PMF.pure (true, 2) := by
  simp [LineEquation.withMessages, LineEquation.queryMsg, Prover.run, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ticking, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]

end CslibFrontierTests.GKRDelegatedMessages
