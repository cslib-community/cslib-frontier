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
* `idealX_law`: the ideal protocol of a quantum ideal functionality (`QIdealFunctionality`) whose
  party port lends one wire and applies X to it. The environment lends its wire, in `|0⟩`, to the
  party and then reads it: the readout is `1` with probability one. A classical
  `IdealFunctionality` cannot act on a lent wire. `idealX_realizes_self` states realization of this
  functionality.
* `nat_loan_uncallable`: a port that lends `ℕ` wires cannot be called by any caller whose register
  is placed by `Wires`, as every register of an execution is. This is why the security notions
  require finite lending types; `fwdProtocol_emulates_self` checks that the lending of a
  composition is found finite.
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

/-! ### Finite lending -/

/-- **A port that lends `ℕ` wires cannot be called.** A call lends an embedding of the lending type
into the caller's register, and a register placed by `Wires` is finite. So two machines that differ
only behind such a port answer every caller of an execution alike, and `QEmulatesWithin` would hold
between them trivially; this is why the security notions require finite lending types. -/
theorem nat_loan_uncallable (W : Type) [Wires W] : IsEmpty (ℕ ↪ W) :=
  ⟨fun e => by
    have : Finite W := Finite.of_equiv (Fin (Wires.card W)) Wires.equiv.symm
    have : Finite ℕ := Finite.of_injective e e.injective
    exact not_finite ℕ⟩

/-- The lending of a composition, a sum of finite families, is found finite (`finite_sumElim`), so
the security notions apply to `fwdProtocol`. -/
theorem fwdProtocol_emulates_self :
    QEmulatesWithin fwdProtocol fwdProtocol Polynomial.X (fun _ _ _ => 0) :=
  QEmulatesWithin.refl fwdProtocol

/-! ### A quantum ideal functionality -/

/-- A quantum ideal functionality whose party port lends one wire and applies X (`setGate true`) to
it. It has no register and keeps no state; its backdoor does nothing. -/
noncomputable def xFunc :
    QIdealFunctionality 1 Unit Unit Unit Unit (fun _ _ => Fin 1) (fun _ _ => Empty) where
  State := Unit
  init _ _ := pure ()
  onInput _ _ _ := fun s => do
    let _ ← ProbOracleComp.query (spec := QDevice (Fin 1))
      ⟨1, Function.Embedding.refl _, .unitary (setGate true)⟩
    pure (some (), s)
  onBackdoor _ _ := fun s => pure ((), s)

/-- The functionality realizes itself: `QRealizesWithin` takes a quantum ideal functionality. -/
theorem idealX_realizes_self :
    QRealizesWithin xFunc.toQProtocol xFunc Polynomial.X (fun _ _ _ => 0) :=
  QEmulatesWithin.refl _

/-- An adversary against the ideal protocol, with no wires, that does nothing. -/
noncomputable abbrev idealAdv : QExecAdversary 1 Unit Unit Unit Unit Unit Bool (fun _ _ => Fin 1)
    (fun _ _ => Empty) (fun _ _ => Empty) where
  Reg _ := Empty
  machine _ _ :=
    { State := Unit
      init := pure ()
      handle _ := fun s => pure (false, s) }

/-- Call the honest party lending the environment's wire, then read the wire. -/
noncomputable def xProg : ProbOracleComp EnvPorts Bool := do
  let _ ← ProbOracleComp.query (spec := EnvPorts) (.inr ⟨.inl (0, ()), lend⟩)
  let m ← ProbOracleComp.query (spec := EnvPorts) (.inl ⟨1, Function.Embedding.refl _, .measure⟩)
  pure (m 0)

/-- The environment: one wire in `|0⟩`, running `xProg`. -/
noncomputable abbrev xEnv :
    QEnvironment 1 Unit Unit Unit Bool (fun _ _ => Fin 1) (fun _ _ => Empty) where
  Reg _ := Fin 1
  init _ _ := basis fun _ => false
  prog _ _ := xProg

/-- The joint register of the ideal execution: the environment's wire, the adversary's (none) and
the ideal protocol's (none). -/
abbrev IdealSys := Fin 1 ⊕ (Empty ⊕ Empty)

/-- The device of that register. -/
abbrev IdealSysPorts := QPorts IdealSys (fun _ : Empty => Empty) OracleSpec.empty

/-- Where the environment's wire lies in the joint register. -/
abbrev idealEnvWire : Fin 1 ↪ IdealSys := (Function.Embedding.refl _).trans Function.Embedding.inl

/-- The only state of the closed ideal system. -/
def idealState (κ : ℕ) : (qExecMachine xFunc.toQProtocol idealAdv κ ∅).State := ((), ())

/-- The functionality's X acts on the wire the environment lends. -/
theorem run_x (κ : ℕ) :
    ((qExecMachine xFunc.toQProtocol idealAdv κ ∅).host (Fin 1)).runFrom xProg (idealState κ) =
      (do
        let _ ← ProbOracleComp.query (spec := IdealSysPorts)
          (.inl ⟨1, idealEnvWire, .unitary (setGate true)⟩)
        let m ← ProbOracleComp.query (spec := IdealSysPorts) (.inl ⟨1, idealEnvWire, .measure⟩)
        pure (m 0, idealState κ)) := by
  simp only [xProg, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure]
  rfl

/-- **A quantum ideal functionality acts on a lent wire.** In the ideal execution, the functionality
applies X to the environment's wire, lent in `|0⟩`: the environment reads `1` with certainty. -/
theorem idealX_law (κ : ℕ) (z : List Bool) :
    qExec xFunc.toQProtocol idealAdv ∅ xEnv κ z = PMF.pure true := by
  rw [qExec_of_init_pure _ _ _ _ _ _ (idealState κ) rfl, run_x, zeroExtend_basis,
    zeroIndex_zeros]
  simp only [map_bind, map_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, closedHandler_unitary, closedHandler_measure, PMF.pure_bind]
  rw [evolve_setGate]
  simp only [measure_basis, PMF.pure_bind, PMF.pure_map]
  simp

end CslibFrontierTests.Crypto.UCQuantumPartyLend
