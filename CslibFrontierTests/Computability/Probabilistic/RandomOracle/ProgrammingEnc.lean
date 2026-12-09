/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Private encoding symbols read: `ProgramCall`, `encProgramCall`.
import all CslibFrontier.Computability.Probabilistic.RandomOracle.Programming

/-!
# Random Oracle Programming Private Encoding Layout Tests

Checks the `enc_structure` wire layout of the private encoding helper in
`CslibFrontier.Computability.Probabilistic.RandomOracle.Programming`:
`ProgramCall` (`encProgramCall`, purely private flattened right-nested helper replacing the
mixed-nesting `encHandlerCall` tuple inside `isPPTOn_programWordHandlerWith`).
-/

namespace CslibFrontierTests.Computability.Probabilistic.RandomOracle.ProgrammingEnc

open Cslib.RandomOracle Turing.MultiTapeTM

example {Caller Log : Type} (input : Caller ↪ List Bool) (encLog : Log ↪ List Bool)
    (caller : Caller) (op : ProgrammingOp) (word : List Bool) (state : ProgrammingState Log) :
    encProgramCall Caller Log input encLog ⟨caller, op, word, state⟩ =
      encProd input (encProd encProgrammingOp (encProd encBits (encProgrammingState Log encLog)))
        (caller, (op, (word, state))) :=
  rfl

end CslibFrontierTests.Computability.Probabilistic.RandomOracle.ProgrammingEnc
