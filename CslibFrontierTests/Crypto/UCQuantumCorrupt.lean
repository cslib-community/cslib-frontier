/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Security
public import CslibFrontierTests.Crypto.UCQuantumCommon

/-!
# A corrupted party driven through a quantum port

The protocol `flipper` has one party, whose port lends one wire: on input `b` the party XORs `b`
into the lent wire. Party `0` is corrupted (`C = {0}`), so `routeCorrupt` refuses the
environment's own calls of it, and the adversary speaks for it through the routed network port.
The adversary `driver` holds no wires; the environment lends it one wire on each call, and the
adversary re-lends that wire to the corrupted party through the routed network port.

* `corrupt_drive_law`: the environment, whose wire starts in `|0⟩`, calls party `0` with input
  `true`, lending its wire, then asks the adversary to drive party `0` with input `b`, lending the
  same wire, and reads the wire. Its call of the party is refused (`none`) and leaves the wire
  alone; the adversary's call reaches the party, which flips the environment's wire by `b`. So the
  readout is `b`, with probability one.

This exercises `QMachine.routeCorrupt` with quantum ports: the corrupted party's port lends wires
through the routed network port, and the lent wire is the environment's, passed on by the
adversary.
-/

@[expose] public section

namespace CslibFrontierTests.Crypto.UCQuantumCorrupt

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open CslibFrontierTests.Crypto.UCQuantumCommon

/-! ### The protocol and the adversary -/

/-- One party whose port lends one wire: on input `b` it XORs `b` into the lent wire. Its register
is empty, and its network port does nothing. -/
noncomputable abbrev flipper :
    QProtocol 1 Bool Unit Unit Unit (fun _ => Empty) (fun _ _ => Fin 1) (fun _ _ => Empty) :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl (_, b) => fun s => do
            let _ ← ProbOracleComp.query
              (spec := QPorts (Empty ⊕ Fin 1) (fun _ : Empty => Empty) OracleSpec.empty)
              (.inl ⟨1, Function.Embedding.inr, .unitary (setGate b)⟩)
            pure (some (), s)
        | .inr () => fun s => pure ((), s) }

/-- What the routed network port lends: one wire for a corrupted party's input, as the party port
does, nothing for a network message. -/
abbrev LRouted : RoutedNetQ 1 Bool Unit → Type :=
  Sum.elim (fun _ : Fin 1 × Bool => Fin 1) (fun _ : Unit => Empty)

/-- The adversary's ports in an activation: the device of the one wire the environment lends (it
has none of its own), and the routed network port. -/
abbrev AdvPorts := QPorts (Empty ⊕ Fin 1) LRouted
  (netSpec (RoutedNetQ 1 Bool Unit) (RoutedNetR Unit Unit))

/-- Speak for party `0` with input `b`, re-lending the wire the environment lent. -/
abbrev driveQuery (b : Bool) : (Σ q : RoutedNetQ 1 Bool Unit, LRouted q ↪ Empty ⊕ Fin 1) :=
  ⟨.inl (0, b), Function.Embedding.inr⟩

/-- An adversary with no wires. On `b` it drives the corrupted party `0` with input `b` on the wire
the environment lends, and reports whether the party answered. -/
noncomputable abbrev driver : QExecAdversary 1 Bool Unit Unit Unit Bool Bool (fun _ _ => Fin 1)
    (fun _ _ => Empty) (fun _ _ => Fin 1) where
  Reg _ := Empty
  machine _ _ :=
    { State := Unit
      init := pure ()
      handle b := fun s => do
        let r ← ProbOracleComp.query (spec := AdvPorts) (.inr (driveQuery b))
        pure (Sum.elim Option.isSome (fun _ => false) r, s) }

/-! ### The environment -/

/-- The environment's ports: the device of its wire, the party port and the adversary, whose calls
lend one wire each. -/
abbrev EnvPorts :=
  QPorts (Fin 1) (Sum.elim (fun _ : Fin 1 × Bool => Fin 1) (fun _ : Bool => Fin 1))
    (execSpec 1 Bool Unit Bool Bool)

/-- The environment lends its only wire. -/
def lend : Fin 1 ↪ Fin 1 := Function.Embedding.refl _

/-- Read the environment's wire. -/
abbrev readZ : QOp (Fin 1) := ⟨1, Function.Embedding.refl _, .measure⟩

/-- Call party `0` with input `true`, lending the wire; have the adversary drive party `0` with
input `b`, lending the wire; read the wire; report `f` of the three answers. -/
def driveProg (b : Bool) (f : Bool → Bool → Bool → Bool) : ProbOracleComp EnvPorts Bool := do
  let r ← ProbOracleComp.query (spec := EnvPorts) (.inr ⟨.inl (0, true), lend⟩)
  let a ← ProbOracleComp.query (spec := EnvPorts) (.inr ⟨.inr b, lend⟩)
  let m ← ProbOracleComp.query (spec := EnvPorts) (.inl readZ)
  pure (f r.isSome a (m 0))

/-- The environment: one wire in `|0⟩`, running `driveProg b f`. -/
noncomputable abbrev driveEnv (b : Bool) (f : Bool → Bool → Bool → Bool) :
    QEnvironment 1 Bool Unit Bool Bool (fun _ _ => Fin 1) (fun _ _ => Fin 1) where
  Reg _ := Fin 1
  init _ _ := basis fun _ => false
  prog _ _ := driveProg b f

/-! ### The execution -/

/-- The corrupted parties: party `0`. -/
abbrev C₀ : Finset (Fin 1) := {0}

/-- The joint register: the environment's wire, the adversary's (none) and the protocol's. -/
abbrev Sys := Fin 1 ⊕ (Empty ⊕ Empty)

/-- The closed system, placed below the environment. -/
noncomputable abbrev CSys (κ : ℕ) := (qExecMachine flipper driver κ C₀).host (Fin 1)

/-- The only state of the closed system. -/
def sysState (κ : ℕ) : (qExecMachine flipper driver κ C₀).State := ((), ())

/-- The device of the joint register. -/
abbrev SysPorts := QPorts Sys (fun _ : Empty => Empty) OracleSpec.empty

/-- Where the environment's wire lies in the joint register. -/
abbrev envWire : Fin 1 ↪ Sys := (Function.Embedding.refl _).trans Function.Embedding.inl

/-- The environment's call of the corrupted party is refused and touches no wire; the adversary's
call reaches the party, which flips the environment's wire by `b`. -/
theorem run_drive (κ : ℕ) (b : Bool) (f : Bool → Bool → Bool → Bool) :
    (CSys κ).runFrom (driveProg b f) (sysState κ) = (do
      let _ ← ProbOracleComp.query (spec := SysPorts) (.inl ⟨1, envWire, .unitary (setGate b)⟩)
      let m ← ProbOracleComp.query (spec := SysPorts) (.inl ⟨1, envWire, .measure⟩)
      pure (f false true (m 0), sysState κ)) := by
  simp only [driveProg, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure]
  rfl

/-- **A corrupted party driven through a quantum port.** The environment's own call of the
corrupted party is refused and leaves its wire in `|0⟩`; the adversary's call, through the routed
network port with the environment's wire re-lent, reaches the party, which flips the wire by `b`. -/
theorem corrupt_drive_law (κ : ℕ) (z : List Bool) (b : Bool) (f : Bool → Bool → Bool → Bool) :
    qExec flipper driver C₀ (driveEnv b f) κ z = PMF.pure (f false true b) := by
  rw [qExec_of_init_pure _ _ _ _ _ _ (sysState κ) rfl, run_drive, zeroExtend_basis,
    zeroIndex_zeros]
  simp only [map_bind, map_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, closedHandler_unitary, closedHandler_measure, PMF.pure_bind]
  rw [evolve_setGate, measure_basis]
  simp only [PMF.pure_bind, PMF.pure_map, Function.comp_apply, Function.update_self,
    Bool.false_xor]

end CslibFrontierTests.Crypto.UCQuantumCorrupt
