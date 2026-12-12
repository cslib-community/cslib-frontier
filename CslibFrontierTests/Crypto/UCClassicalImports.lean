/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

-- module: exempt (inspect the transitive import environment with run_cmd)
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Computational
import CslibFrontier.Crypto.Protocols.UC.ObliviousTransfer
import CslibFrontier.Crypto.Protocols.UC.Composition
import CslibFrontier.Crypto.Protocols.UC.GlobalSetup
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Crypto.Protocols.UC.Machine.SimulateGlobal
import Lean.Elab.Command

/-! Classical clients can use computational UC, ideal OT, composition, global setup and the
machine simulation lemmas (`UC.Machine.Simulate`, `UC.Machine.SimulateGlobal`) independently of the
quantum UC execution (`CslibFrontier.Crypto.Protocols.UC.Quantum`) and of the quantum device and
density-matrix modules it builds on. -/

open Lean Elab Command in
run_cmd do
  for name in (← getEnv).header.moduleNames do
    if (`CslibFrontier.Crypto.Protocols.UC.Quantum).isPrefixOf name ||
        (`CslibFrontier.Computability.Circuit.Quantum).isPrefixOf name ||
        (`CslibFrontier.Foundations.Quantum).isPrefixOf name then
      throwError "classical UC imports the quantum execution dependency {name}"
