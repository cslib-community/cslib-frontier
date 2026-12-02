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
# A qubit moved from the environment to the adversary and back

The environment has one wire and lends it to the adversary on every call. The adversary has a
register of one wire, which starts in `|0⟩`. On `take` it swaps the lent wire with its own, so the
qubit moves into its register and stays there after the activation; on `give`, in a later
activation, it swaps them back.

* `transfer_basis`: with the environment's wire in the basis state `b`, while the adversary holds
  the qubit the environment's wire reads `0` and the adversary's reads `b`; after `give`, the
  environment's wire reads `b` again.
* `roundTrip_preserves`: for every initial state `ρ` of the environment's wire (mixed states
  included) and every one-qubit unitary `U`, sending the qubit to the adversary and back, then
  applying `U` and measuring, has the law of applying `U` and measuring without the round trip.
  So the state comes back unchanged, coherences included.
-/

@[expose] public section

namespace CslibFrontierTests.Crypto.UCQuantumTransfer

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

/-! ### The protocol and the adversary -/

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

/-- The adversary's commands: swap the lent wire in, read its own wire, swap the lent wire out. -/
inductive Cmd | take | peek | give
  deriving DecidableEq

/-- The adversary's ports in an activation: the device of its own wire and the lent wire, in that
order, and the protocol's routed network port. -/
abbrev AdvPorts := QPorts (Fin 1 ⊕ Fin 1)
  (Sum.elim (fun _ : Fin 1 × Unit => Empty) (fun _ : Unit => Empty))
  (netSpec (RoutedNetQ 1 Unit Unit) (RoutedNetR Unit Unit))

/-- Exchange two bits. -/
def swapBits (x : Fin 2 → Bool) : Fin 2 → Bool := ![x 1, x 0]

theorem swapBits_involutive : Function.Involutive swapBits := fun x => by
  funext i
  fin_cases i <;> rfl

/-- Exchange two wires. -/
noncomputable def swapGate : Gate 2 := Gate.ofInvolutive swapBits swapBits_involutive

/-- The adversary's own wire and the lent wire, in that order. -/
def ownLent : Fin 2 ↪ Fin 1 ⊕ Fin 1 := ⟨![.inl 0, .inr 0], by decide⟩

/-- Swap the lent wire with the adversary's own wire. -/
noncomputable abbrev swapOp : QOp (Fin 1 ⊕ Fin 1) := ⟨2, ownLent, .unitary swapGate⟩

/-- Read the adversary's own wire. -/
abbrev peekOp : QOp (Fin 1 ⊕ Fin 1) := ⟨1, Function.Embedding.inl, .measure⟩

/-- An adversary with a register of one wire, which holds whatever is swapped into it. -/
noncomputable abbrev holder : QExecAdversary 1 Unit Unit Unit Unit Cmd Bool (fun _ _ => Empty)
    (fun _ _ => Empty) (fun _ _ => Fin 1) where
  Reg _ := Fin 1
  machine _ _ :=
    { State := Unit
      init := pure ()
      handle
        | .take => fun s => do
            let _ ← ProbOracleComp.query (spec := AdvPorts) (.inl swapOp)
            pure (false, s)
        | .peek => fun s => do
            let b ← ProbOracleComp.query (spec := AdvPorts) (.inl peekOp)
            pure (b 0, s)
        | .give => fun s => do
            let _ ← ProbOracleComp.query (spec := AdvPorts) (.inl swapOp)
            pure (false, s) }

/-! ### The environments -/

/-- The environment's ports: the device of its wire, the party port and the adversary, whose calls
lend one wire. -/
abbrev EnvPorts :=
  QPorts (Fin 1) (Sum.elim (fun _ : Fin 1 × Unit => Empty) (fun _ : Cmd => Fin 1))
    (execSpec 1 Unit Unit Cmd Bool)

/-- The environment lends its only wire on every call. -/
def lend : Fin 1 ↪ Fin 1 := Function.Embedding.refl _

/-- Read the environment's wire. -/
abbrev readZ : QOp (Fin 1) := ⟨1, Function.Embedding.refl _, .measure⟩

/-- Apply `U` to the environment's wire. -/
noncomputable abbrev gateZ (U : Gate 1) : QOp (Fin 1) := ⟨1, Function.Embedding.refl _, .unitary U⟩

/-- Lend the wire to `take`, read the own wire (now empty), let the adversary read the qubit, take
it back, read it, and report `f` of the three readouts. -/
def transferProg (f : Bool → Bool → Bool → Bool) : ProbOracleComp EnvPorts Bool := do
  let _ ← ProbOracleComp.query (spec := EnvPorts) (.inr ⟨.inr .take, lend⟩)
  let z₁ ← ProbOracleComp.query (spec := EnvPorts) (.inl readZ)
  let a ← ProbOracleComp.query (spec := EnvPorts) (.inr ⟨.inr .peek, lend⟩)
  let _ ← ProbOracleComp.query (spec := EnvPorts) (.inr ⟨.inr .give, lend⟩)
  let z₂ ← ProbOracleComp.query (spec := EnvPorts) (.inl readZ)
  pure (f (z₁ 0) a (z₂ 0))

/-- `transferProg f`, with the wire starting in the basis state `b`. -/
noncomputable abbrev transferEnv (b : Bool) (f : Bool → Bool → Bool → Bool) :
    QEnvironment 1 Unit Unit Cmd Bool (fun _ _ => Empty) (fun _ _ => Fin 1) where
  Reg _ := Fin 1
  init _ _ := basis ![b]
  prog _ _ := transferProg f

/-- Send the qubit to the adversary and get it back in a later activation, then apply `U` and
read the wire. -/
noncomputable def roundTripProg (U : Gate 1) : ProbOracleComp EnvPorts Bool := do
  let _ ← ProbOracleComp.query (spec := EnvPorts) (.inr ⟨.inr .take, lend⟩)
  let _ ← ProbOracleComp.query (spec := EnvPorts) (.inr ⟨.inr .give, lend⟩)
  let _ ← ProbOracleComp.query (spec := EnvPorts) (.inl (gateZ U))
  let z ← ProbOracleComp.query (spec := EnvPorts) (.inl readZ)
  pure (z 0)

/-- Apply `U` and read the wire, keeping the qubit. -/
noncomputable def keepProg (U : Gate 1) : ProbOracleComp EnvPorts Bool := do
  let _ ← ProbOracleComp.query (spec := EnvPorts) (.inl (gateZ U))
  let z ← ProbOracleComp.query (spec := EnvPorts) (.inl readZ)
  pure (z 0)

/-- An environment whose wire starts in `ρ` and runs `prog`. -/
noncomputable abbrev envOf (ρ : DeviceState 1 Unit Unit) (prog : ProbOracleComp EnvPorts Bool) :
    QEnvironment 1 Unit Unit Cmd Bool (fun _ _ => Empty) (fun _ _ => Fin 1) where
  Reg _ := Fin 1
  init _ _ := ρ
  prog _ _ := prog

/-! ### The execution -/

/-- The joint register: the environment's wire, the adversary's and the protocol's. -/
abbrev Sys := Fin 1 ⊕ (Fin 1 ⊕ Empty)

/-- The closed system, placed below the environment. -/
noncomputable abbrev TSys (κ : ℕ) := (qexecMachine echoQ holder κ ∅).host (Fin 1)

/-- The only state of the closed system. -/
def sysState (κ : ℕ) : (qexecMachine echoQ holder κ ∅).State := ((), ())

/-- The device of the joint register. -/
abbrev SysPorts := QPorts Sys (fun _ : Empty => Empty) OracleSpec.empty

/-- Where the swapped pair lies in the joint register. -/
abbrev swapWires : Fin 2 ↪ Sys := ownLent.trans (outerWires (OP := Empty) lend)

/-- Where the adversary's wire lies in the joint register. -/
abbrev advWire : Fin 1 ↪ Sys := Function.Embedding.inl.trans (outerWires (OP := Empty) lend)

/-- Where the environment's wire lies in the joint register. -/
abbrev envWire : Fin 1 ↪ Sys := (Function.Embedding.refl _).trans Function.Embedding.inl

/-- The environment's program against the closed system: the adversary's swaps and readout act
on the joint register. -/
theorem run_transfer (κ : ℕ) (f : Bool → Bool → Bool → Bool) :
    (TSys κ).runFrom (transferProg f) (sysState κ) = (do
      let _ ← ProbOracleComp.query (spec := SysPorts) (.inl ⟨2, swapWires, .unitary swapGate⟩)
      let z₁ ← ProbOracleComp.query (spec := SysPorts) (.inl ⟨1, envWire, .measure⟩)
      let a ← ProbOracleComp.query (spec := SysPorts) (.inl ⟨1, advWire, .measure⟩)
      let _ ← ProbOracleComp.query (spec := SysPorts) (.inl ⟨2, swapWires, .unitary swapGate⟩)
      let z₂ ← ProbOracleComp.query (spec := SysPorts) (.inl ⟨1, envWire, .measure⟩)
      pure (f (z₁ 0) (a 0) (z₂ 0), sysState κ)) := by
  simp only [transferProg, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure]
  rfl

/-- The round trip: two swaps, in two activations, then `U` and the readout. -/
theorem run_roundTrip (κ : ℕ) (U : Gate 1) :
    (TSys κ).runFrom (roundTripProg U) (sysState κ) = (do
      let _ ← ProbOracleComp.query (spec := SysPorts) (.inl ⟨2, swapWires, .unitary swapGate⟩)
      let _ ← ProbOracleComp.query (spec := SysPorts) (.inl ⟨2, swapWires, .unitary swapGate⟩)
      let _ ← ProbOracleComp.query (spec := SysPorts) (.inl ⟨1, envWire, .unitary U⟩)
      let z ← ProbOracleComp.query (spec := SysPorts) (.inl ⟨1, envWire, .measure⟩)
      pure (z 0, sysState κ)) := by
  simp only [roundTripProg, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure]
  rfl

/-- Without the round trip: `U` and the readout. -/
theorem run_keep (κ : ℕ) (U : Gate 1) :
    (TSys κ).runFrom (keepProg U) (sysState κ) = (do
      let _ ← ProbOracleComp.query (spec := SysPorts) (.inl ⟨1, envWire, .unitary U⟩)
      let z ← ProbOracleComp.query (spec := SysPorts) (.inl ⟨1, envWire, .measure⟩)
      pure (z 0, sysState κ)) := by
  simp only [keepProg, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure]
  rfl

/-! ### The qubit moves -/

/-- The number of wires of the joint register. -/
abbrev N : ℕ := Wires.card Sys

/-- The environment's wire in the basis state `b`, and the adversary's wire appended in `|0⟩`. -/
theorem zeroIndex_one (b : Bool) :
    zeroIndex (a := 1) (Wires.card (Fin 1 ⊕ Empty)) ![b] = ![b, false] := by
  funext i
  obtain ⟨i, hi⟩ := i
  change i < 2 at hi
  interval_cases i <;> rfl

theorem swap_basis (b c : Bool) :
    (basis (N := N) ![b, c]).evolve (place (swapWires.trans Wires.equiv.toEmbedding) swapGate) =
      basis ![c, b] := by
  apply evolve_basis_ofPerm
  · intro i
    fin_cases i <;> rfl
  · intro j hj
    obtain ⟨j, hj2⟩ := j
    change j < 2 at hj2
    exfalso
    interval_cases j
    · exact hj ⟨1, rfl⟩
    · exact hj ⟨0, rfl⟩

/-- **The qubit moves.** With the environment's wire in the basis state `b` and the adversary's in
`0`: after lending, the environment reads `0` and the adversary reads `b`; after the adversary
gives the wire back, the environment reads `b`. -/
theorem transfer_basis (κ : ℕ) (z : List Bool) (b : Bool) (f : Bool → Bool → Bool → Bool) :
    qexec echoQ holder ∅ (transferEnv b f) κ z = PMF.pure (f false b b) := by
  rw [qexec_of_init_pure _ _ _ _ _ _ (sysState κ) rfl, run_transfer, zeroExtend_basis,
    zeroIndex_one]
  simp only [map_bind, map_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, closedHandler_unitary, closedHandler_measure, PMF.pure_bind,
    swap_basis, measure_basis, PMF.pure_map]
  rfl

/-! ### The state survives the round trip -/

theorem swapGate_mul_self : swapGate * swapGate = 1 := by
  apply Subtype.ext
  simp only [Submonoid.coe_mul, Submonoid.coe_one]
  ext y x
  simp only [swapGate, Gate.ofInvolutive, Matrix.mul_apply, Gate.ofPerm_apply, Matrix.one_apply,
    Function.Involutive.coe_toPerm]
  rw [Finset.sum_eq_single (swapBits x) (fun b _ hb => by simp [hb]) (by simp)]
  simp [swapBits_involutive x]

/-- **The state survives the round trip.** For every initial state `ρ` of the environment's wire
and every one-qubit unitary `U`, sending the qubit to the adversary and getting it back in a later
activation, then applying `U` and reading the wire, has the law of applying `U` and reading the
wire with no round trip. -/
theorem roundTrip_preserves (κ : ℕ) (z : List Bool) (ρ : DeviceState 1 Unit Unit) (U : Gate 1) :
    qexec echoQ holder ∅ (envOf ρ (roundTripProg U)) κ z =
      qexec echoQ holder ∅ (envOf ρ (keepProg U)) κ z := by
  rw [qexec_of_init_pure _ _ _ _ _ _ (sysState κ) rfl,
    qexec_of_init_pure _ _ _ _ _ _ (sysState κ) rfl, run_roundTrip, run_keep]
  simp only [map_bind, map_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, closedHandler_unitary, closedHandler_measure, PMF.pure_bind]
  rw [← DeviceState.evolve_mul (place (swapWires.trans Wires.equiv.toEmbedding) swapGate)
    (place (swapWires.trans Wires.equiv.toEmbedding) swapGate), ← map_mul, swapGate_mul_self,
    map_one, DeviceState.evolve_one]

end CslibFrontierTests.Crypto.UCQuantumTransfer
