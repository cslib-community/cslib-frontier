/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Security
public import CslibFrontierTests.Crypto.UCQuantumCommon
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Controller.Circuit

/-!
# A party port that lends a wire

The party port of the protocol lends one wire of the environment. The protocol is
`QProtocol.compose forwarder hadamardFunc`: the honest party of `forwarder` has no register and
keeps no quantum state; it answers its input by calling the party port of the subroutine, re-lending
the wire it was lent. The subroutine `hadamardFunc` is a functionality (no register) whose party
port lends one wire and applies a Hadamard to it.

* `partyLend_law`: the environment, whose wire starts in `|0⟩`, applies a Hadamard to its wire,
  calls the honest party lending the wire, and reads the wire. The functionality's Hadamard, two
  hops below the environment, cancels the environment's own, so the readout is `0` with probability
  one. Without the party call the readout would be uniform.
-/

@[expose] public section

namespace CslibFrontierTests.Crypto.UCQuantumPartyLend

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open CslibFrontierTests.Crypto.UCQuantumCommon

/-! ### The protocol -/

/-- A functionality whose party port lends one wire and applies a Hadamard to it. It has no
register, and its network port does nothing. -/
noncomputable abbrev hadamardFunc :
    QProtocol 1 Unit Unit Unit Unit (fun _ => Empty) (fun _ _ => Fin 1) (fun _ _ => Empty) :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl _ => fun s => do
            let _ ← ProbOracleComp.query
              (spec := QPorts (Empty ⊕ Fin 1) (fun _ : Empty => Empty) OracleSpec.empty)
              (.inl ⟨1, Function.Embedding.inr, .unitary Gate.hadamard⟩)
            pure (some (), s)
        | .inr () => fun s => pure ((), s) }

/-- The forwarding party's ports: the device of the one wire it is lent (it has none of its own),
and the subroutine's party port, which lends one wire. -/
abbrev FwdPorts :=
  QPorts (Empty ⊕ Fin 1) (fun _ : Fin 1 × Unit => Fin 1) (partySpec 1 Unit Unit)

/-- A hybrid protocol whose party port lends one wire: the party answers its input by calling the
subroutine's party port with the same input, re-lending the wire. It has no register; its network
port does nothing. -/
abbrev forwarder : QHybridProtocol 1 Unit Unit Unit Unit Unit Unit (fun _ => Empty)
    (fun _ _ => Fin 1) (fun _ _ => Fin 1) (fun _ _ => Empty) :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl p => fun s => (fun r => (r, s)) <$>
            ProbOracleComp.query (spec := FwdPorts) (.inr ⟨p, Function.Embedding.inr⟩)
        | .inr () => fun s => pure ((), s) }

/-- The protocol: the forwarder with the Hadamard functionality as its subroutine. -/
noncomputable abbrev fwdProtocol := QProtocol.compose forwarder hadamardFunc

/-- The network port of `fwdProtocol`: the forwarder's own message, and the functionality's routed
network port. -/
abbrev NetQπ := Unit ⊕ RoutedNetQ 1 Unit Unit

/-- The replies of that network port. -/
abbrev NetRπ := Unit ⊕ RoutedNetR Unit Unit

/-- What a call of that network port lends: one wire for a corrupted party's input of the
functionality, nothing otherwise. -/
abbrev LNπ : NetQπ → Type :=
  Sum.elim (fun _ => Empty) (Sum.elim (fun _ : Fin 1 × Unit => Fin 1) (fun _ => Empty))

/-- An adversary with no wires that does nothing. -/
noncomputable abbrev idleAdv : QExecAdversary 1 Unit Unit NetQπ NetRπ Unit Bool (fun _ _ => Fin 1)
    (fun _ => LNπ) (fun _ _ => Empty) where
  Reg _ := Empty
  machine _ _ :=
    { State := Unit
      init := pure ()
      handle _ := fun s => pure (false, s) }

/-! ### The environment -/

/-- The environment's ports: the device of its wire, the party port, whose calls lend one wire,
and the adversary, whose calls lend none. -/
abbrev EnvPorts :=
  QPorts (Fin 1) (Sum.elim (fun _ : Fin 1 × Unit => Fin 1) (fun _ : Unit => Empty))
    (execSpec 1 Unit Unit Unit Bool)

/-- The environment lends its only wire. -/
def lend : Fin 1 ↪ Fin 1 := Function.Embedding.refl _

/-- Apply a Hadamard to the environment's wire, call the honest party lending it, read the wire,
and output the negated readout. -/
noncomputable def lendProg : ProbOracleComp EnvPorts Bool := do
  let _ ← ProbOracleComp.query (spec := EnvPorts)
    (.inl ⟨1, Function.Embedding.refl _, .unitary Gate.hadamard⟩)
  let _ ← ProbOracleComp.query (spec := EnvPorts) (.inr ⟨.inl (0, ()), lend⟩)
  let m ← ProbOracleComp.query (spec := EnvPorts) (.inl ⟨1, Function.Embedding.refl _, .measure⟩)
  pure !(m 0)

/-- The environment: one wire in `|0⟩`, running `lendProg`. -/
noncomputable abbrev lendEnv :
    QEnvironment 1 Unit Unit Unit Bool (fun _ _ => Fin 1) (fun _ _ => Empty) where
  Reg _ := Fin 1
  init _ _ := basis fun _ => false
  prog _ _ := lendProg

/-! ### The execution -/

/-- The joint register: the environment's wire, the adversary's (none) and the protocol's (none:
the forwarder's and the functionality's). -/
abbrev Sys := Fin 1 ⊕ (Empty ⊕ (Empty ⊕ Empty))

/-- The closed system, placed below the environment. -/
noncomputable abbrev LSys (κ : ℕ) := (qExecMachine fwdProtocol idleAdv κ ∅).host (Fin 1)

/-- The only state of the closed system. -/
def sysState (κ : ℕ) : (qExecMachine fwdProtocol idleAdv κ ∅).State := ((), ((), ()))

/-- The device of the joint register. -/
abbrev SysPorts := QPorts Sys (fun _ : Empty => Empty) OracleSpec.empty

/-- Where the environment's wire lies in the joint register. -/
abbrev envWire : Fin 1 ↪ Sys := (Function.Embedding.refl _).trans Function.Embedding.inl

/-- The functionality's Hadamard, two hops below the environment, acts on the environment's wire. -/
theorem run_lend (κ : ℕ) :
    (LSys κ).runFrom lendProg (sysState κ) = (do
      let _ ← ProbOracleComp.query (spec := SysPorts) (.inl ⟨1, envWire, .unitary Gate.hadamard⟩)
      let _ ← ProbOracleComp.query (spec := SysPorts) (.inl ⟨1, envWire, .unitary Gate.hadamard⟩)
      let m ← ProbOracleComp.query (spec := SysPorts) (.inl ⟨1, envWire, .measure⟩)
      pure (!(m 0), sysState κ)) := by
  simp only [lendProg, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure]
  rfl

/-- **A party port that lends a wire.** The honest party forwards the environment's wire to the
functionality, whose Hadamard cancels the environment's: the readout is `0` with certainty. -/
theorem partyLend_law (κ : ℕ) (z : List Bool) :
    qExec fwdProtocol idleAdv ∅ lendEnv κ z = PMF.pure true := by
  rw [qExec_of_init_pure _ _ _ _ _ _ (sysState κ) rfl, run_lend, zeroExtend_basis,
    zeroIndex_zeros]
  simp only [map_bind, map_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, closedHandler_unitary, closedHandler_measure, PMF.pure_bind]
  rw [← DeviceState.evolve_mul, ← map_mul, Gate.hadamard_mul_self, map_one,
    DeviceState.evolve_one]
  simp only [measure_basis, PMF.pure_bind, PMF.pure_map]
  rfl

end CslibFrontierTests.Crypto.UCQuantumPartyLend
