/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Worlds
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith

/-!
# Runs against a closed machine, call by call

A port call lends wires of the caller to the machine. `QMachine.closedCall_inr_eq_map`
expresses the activation as a run against an oracle on the joint device state. A proof about
activations against every stateful oracle can therefore specialize to the closed handler
`QMachine.closedCall` of `Worlds.lean`.

`QMachine.activationState` and `QMachine.outerState` select the machine state on which an
activation invariant or a composition invariant is evaluated.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

variable {O : Type} {ιE : Type} {LE : ιE → Type} {E : ιE → Type}

namespace QMachine

/-- The state returned by an activation run against a stateful oracle. -/
abbrev activationState {Reply State OracleState : Type*} (out : (Reply × State) × OracleState) :
    State := out.1.2

/-- The outer machine's state in the result of a run against a composition. -/
abbrev outerState {Output Outer Inner : Type*} (out : Output × (Outer × Inner)) : Outer :=
  out.2.1

variable {WZ : Type} [Wires WZ] [Wires O] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- A call lending `e` is the activation run against a stateful oracle on the device state: the
closed device, with the activation's wires placed by `resolve e`. A hypothesis about the
activations stated against every stateful oracle applies here. -/
theorem closedCall_inr_eq_map
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E) (i : ιE) (e : LE i ↪ WZ)
    (st : M.State × DeviceState (Wires.card (WZ ⊕ O)) Ref Unit) :
    closedCall M WZ Ref (.inr ⟨i, e⟩) st =
      (ProbOracleComp.runWith
        (fun x => ProbOracleComp.runWith (closedHandler (WZ ⊕ O)) (wireMap (resolve e) x))
        ((M.handle i).run st.1) st.2).map
        fun ⟨⟨reply, state⟩, device⟩ => (reply, state, device) := by
  rw [closedCall_inr, ProbOracleComp.runWith_simulate]

end QMachine

end Cslib.Crypto.Protocols.UC.Quantum
