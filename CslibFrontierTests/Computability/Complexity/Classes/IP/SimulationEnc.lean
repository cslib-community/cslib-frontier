/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Private encoding symbols read: `InstructionObs`, `encInstructionObs`, `AliveStepIn`,
-- `encAliveStepIn`, `AliveRunIn`, `encAliveRunIn`.
import all CslibFrontier.Computability.Complexity.Classes.IP.Simulation

/-!
# IP Simulation Private Encoding Layout Tests

Checks the `enc_structure` wire layouts of the private encoding helpers in
`CslibFrontier.Computability.Complexity.Classes.IP.Simulation`:
`InstructionObs` (`encInstructionObs`, bit-for-bit identical to the 5-tuple encoding in
`computableInPolyTime_instruction`), `AliveStepIn` (`encAliveStepIn`, purely private flattened
right-nested helper in `computableInPolyTime_answerFromHistory` and
`computableInPolyTime_aliveStep`), and `AliveRunIn` (`encAliveRunIn`, bit-for-bit identical to
`encProd encBits (encProd encBits (encList encEntry))`).
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.IP.SimulationEnc

open Cslib.Complexity.Interaction Turing.MultiTapeTM

example {k : ℕ} {Control Operation : Type} [Finite Control] [Fintype Operation]
    (st : Option Control) (inp : Option Bool) (work : Fin k → Option Bool)
    (ans : Operation → Option Bool) (coin : Bool) :
    encInstructionObs (k := k) (Control := Control) (Operation := Operation)
        ⟨st, inp, work, ans, coin⟩ =
      encProd (encFinite (Option Control)) (encProd (encFinEnum (Option Bool))
        (encProd (encFinEnum (Fin k → Option Bool)) (encProd (encFinite (Operation → Option Bool))
          encBool))) (st, (inp, (work, (ans, coin)))) :=
  rfl

example {k : ℕ} {Control Operation Entry : Type} [Finite Control] [Fintype Operation]
    (encEntry : Entry ↪ List Bool) (fuel : ℕ)
    (state : AliveState k Control Operation Entry) (coin : Bool) :
    encAliveStepIn (k := k) (Control := Control) (Operation := Operation) encEntry
        ⟨fuel, state, coin⟩ =
      encProd encUnary (encProd (encAliveState encEntry) encBool) (fuel, (state, coin)) :=
  rfl

example {Entry : Type} (encEntry : Entry ↪ List Bool)
    (input coins : List Bool) (history : List Entry) :
    encAliveRunIn encEntry ⟨input, coins, history⟩ =
      encProd encBits (encProd encBits (encList encEntry)) (input, (coins, history)) :=
  rfl

end CslibFrontierTests.Computability.Complexity.Classes.IP.SimulationEnc
