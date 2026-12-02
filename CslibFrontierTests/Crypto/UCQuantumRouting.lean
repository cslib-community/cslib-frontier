/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Security
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Controller.Circuit

/-!
# Phase coherence across activations

The adversary has a register of one wire, starting in `|0⟩`. It applies a Hadamard to it in one
activation and another Hadamard in a later one. In between, the environment calls an honest party,
and activates the adversary for a purely classical network call (`liftC`). The environment has no
wires and lends none, so all its calls are classical (`liftC`). The adversary's wire stays in the
joint state the whole time, so the two Hadamards cancel and the readout is `0` with certainty
(`phase_interference`). Losing the relative phase of `(|0⟩ + |1⟩)/√2` between the activations would
make that readout uniform.
-/

@[expose] public section

namespace CslibFrontierTests.Crypto.UCQuantumRouting

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

/-! ### The scenario -/

/-- One party that answers every input, and a network port that answers every query. -/
abbrev echo : Protocol 1 Unit Unit Unit Unit := fun _ _ =>
  { State := Unit
    init := pure ()
    handle
      | .inl _ => fun s => pure (some (), s)
      | .inr _ => fun s => pure ((), s) }

/-- `echo` as a quantum protocol: no register, and its ports lend nothing. -/
abbrev echoQ : QProtocol 1 Unit Unit Unit Unit (fun _ => Empty) (fun _ _ => Empty)
    (fun _ _ => Empty) :=
  Protocol.toQ echo

/-- The adversary's commands: a Hadamard, a classical network call, a Hadamard and a readout. -/
inductive Cmd | hadamard | ping | readout

/-- The adversary's ports in an activation: the device of its own wire (it is lent none), and the
protocol's routed network port. -/
abbrev AdvPorts := QPorts (Fin 1 ⊕ Empty)
  (Sum.elim (fun _ : Fin 1 × Unit => Empty) (fun _ : Unit => Empty))
  (netSpec (RoutedNetQ 1 Unit Unit) (RoutedNetR Unit Unit))

/-- Hadamard on the adversary's own wire. -/
noncomputable abbrev hOp : QOp (Fin 1 ⊕ Empty) :=
  ⟨1, Function.Embedding.inl, .unitary Gate.hadamard⟩

/-- Read the adversary's own wire. -/
abbrev mOp : QOp (Fin 1 ⊕ Empty) := ⟨1, Function.Embedding.inl, .measure⟩

/-- An adversary with one wire of its own, kept across activations. Its network call is classical:
`liftC` lends no wires. -/
noncomputable abbrev phaseAdv : QExecAdversary 1 Unit Unit Unit Unit Cmd Bool (fun _ _ => Empty)
    (fun _ _ => Empty) (fun _ _ => Empty) where
  Reg _ := Fin 1
  machine _ _ :=
    { State := Unit
      init := pure ()
      handle
        | .hadamard => fun s => do
            let _ ← ProbOracleComp.query (spec := AdvPorts) (.inl hOp)
            pure (false, s)
        | .ping => fun s => do
            let _ ← (liftC (.inr ()) : ProbOracleComp AdvPorts _)
            pure (false, s)
        | .readout => fun s => do
            let _ ← ProbOracleComp.query (spec := AdvPorts) (.inl hOp)
            let b ← ProbOracleComp.query (spec := AdvPorts) (.inl mOp)
            pure (b 0, s) }

/-- The environment's ports: no wires, and the party port and the adversary, which lend none. -/
abbrev EnvPorts :=
  QPorts (Fin 0) (Sum.elim (fun _ : Fin 1 × Unit => Empty) (fun _ : Cmd => Empty))
    (execSpec 1 Unit Unit Cmd Bool)

/-- Hadamard, an honest party call, a classical activation, then Hadamard and readout; output the
negated readout. -/
def phaseProg : ProbOracleComp EnvPorts Bool := do
  let _ ← (liftC (.inr .hadamard) : ProbOracleComp EnvPorts _)
  let _ ← (liftC (.inl (0, ())) : ProbOracleComp EnvPorts _)
  let _ ← (liftC (.inr .ping) : ProbOracleComp EnvPorts _)
  let b ← (liftC (.inr .readout) : ProbOracleComp EnvPorts _)
  pure !b

/-- The environment: no wires, running `phaseProg`. -/
noncomputable abbrev phaseEnv :
    QEnvironment 1 Unit Unit Cmd Bool (fun _ _ => Empty) (fun _ _ => Empty) where
  Reg _ := Fin 0
  init _ _ := basis fun _ => false
  prog _ _ := phaseProg

/-! ### The execution -/

/-- The joint register: the environment's (no) wires, the adversary's and the protocol's. -/
abbrev Sys := Fin 0 ⊕ (Fin 1 ⊕ Empty)

/-- The closed system, placed below the environment. -/
noncomputable abbrev PhaseSys (κ : ℕ) := (qexecMachine echoQ phaseAdv κ ∅).host (Fin 0)

/-- The only state of the closed system. -/
def sysState (κ : ℕ) : (qexecMachine echoQ phaseAdv κ ∅).State := ((), ())

/-- The device of the joint register. -/
abbrev SysPorts := QPorts Sys (fun _ : Empty => Empty) OracleSpec.empty

/-- Where the adversary's wire lies in the joint register. -/
abbrev advWire : Fin 1 ↪ Sys :=
  Function.Embedding.inl.trans
    (outerWires (OP := Empty) (Function.Embedding.ofIsEmpty : Empty ↪ Fin 0))

/-- The linked system issues exactly the adversary's three device operations: the party call and
the classical activation touch no wire. -/
theorem run_phase (κ : ℕ) :
    (PhaseSys κ).runFrom phaseProg (sysState κ) = (do
      let _ ← ProbOracleComp.query (spec := SysPorts)
        (.inl ⟨1, advWire, .unitary Gate.hadamard⟩)
      let _ ← ProbOracleComp.query (spec := SysPorts)
        (.inl ⟨1, advWire, .unitary Gate.hadamard⟩)
      let b ← ProbOracleComp.query (spec := SysPorts) (.inl ⟨1, advWire, .measure⟩)
      pure (!b 0, sysState κ)) := by
  simp only [phaseProg, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure]
  rfl

/-! ### Results -/

/-- **Interference is visible.** The two Hadamards on the adversary's wire, in different
activations with an honest party call and a classical network call in between, cancel: the readout
is `0` with certainty, so the environment outputs `true`. -/
theorem phase_interference (κ : ℕ) (z : List Bool) :
    qexec echoQ phaseAdv ∅ phaseEnv κ z = PMF.pure true := by
  rw [qexec_of_init_pure _ _ _ _ _ _ (sysState κ) rfl, run_phase, zeroExtend_basis,
    zeroIndex_zeros]
  simp only [map_bind, map_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, closedHandler_unitary, closedHandler_measure, PMF.pure_bind]
  rw [← DeviceState.evolve_mul, ← map_mul, Gate.hadamard_mul_self, map_one,
    DeviceState.evolve_one]
  simp only [measure_basis, PMF.pure_bind, PMF.pure_map]
  rfl

end CslibFrontierTests.Crypto.UCQuantumRouting
