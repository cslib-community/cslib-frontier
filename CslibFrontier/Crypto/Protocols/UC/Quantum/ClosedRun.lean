/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Worlds
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith

/-!
# Runs against a closed machine, call by call

A program with wires `WZ` run against a closed quantum machine (`QMachine.run`,
`QMachine.runState`) is a run of the program against one stateful oracle: each call of the
program is answered by the hosted machine, with the device of the joint register `WZ ⊕ O` closed
(`QMachine.closedCall`). Its state is the machine's state together with the joint device state.
This is the form in which a property of the machine's activations, stated against every stateful
oracle, becomes a property of whole runs by induction on the program: the device state is carried
through the induction, so the activations between the ones a proof is about need not be classical.

`Worlds.lean` uses the same oracle privately for its exact steps and for identical-until-bad; this
module makes it available to other steps (`SampleSwap.lean`, `Truncation.lean`).

## Main definitions

* `QMachine.closedCall`: one call of a program against a closed machine, with the device closed.

## Main results

* `QMachine.runState_eq_closedCall`, `QMachine.run_eq_closedCall`: running against a closed
  machine is a run against `closedCall`, from the machine's initial state and the program's state
  with the machine's register appended in `|0⟩`.
* `QMachine.closedCall_inl`, `QMachine.closedCall_inr`: a device call passes through and leaves
  the machine's state; a port call runs the activation, renamed by `resolve`, against the closed
  device.
* `QMachine.closedCall_inr_eq_map`: a port call is the activation run against a stateful oracle on
  the device state.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

variable {O : Type} {ιE : Type} {LE : ιE → Type} {E : ιE → Type} {α : Type}

namespace QMachine

/-- The state returned by an activation run against a stateful oracle. -/
abbrev activationState {Reply State OracleState : Type*} (out : (Reply × State) × OracleState) :
    State := out.1.2

/-- The outer machine's state in the result of a run against a composition. -/
abbrev outerState {Output Outer Inner : Type*} (out : Output × (Outer × Inner)) : Outer :=
  out.2.1

/-- One call of a program with wires `WZ` against a closed machine, with the device closed: the
hosted activation run against the device of the joint register `WZ ⊕ O`, as a stateful oracle on
the joint state of the machine and the register. -/
@[expose] noncomputable def closedCall
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E) (WZ : Type) [Wires WZ]
    [Wires O] (Ref : Type) [Fintype Ref] [DecidableEq Ref] :
    (q : QOp WZ ⊕ (Σ i : ιE, LE i ↪ WZ)) →
      StateT (M.State × DeviceState (Wires.card (WZ ⊕ O)) Ref Unit) PMF ((QPorts WZ LE E) q) :=
  fun q st => (ProbOracleComp.runWith (closedHandler (WZ ⊕ O)) (((M.host WZ).handle q).run st.1)
    st.2).map fun ⟨⟨a, b⟩, c⟩ => (a, b, c)

variable {WZ : Type} [Wires WZ] [Wires O] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **`runState` is a run against the closed calls**, from the machine's initial state. -/
theorem runState_eq_closedCall
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    M.runState Z ρ = M.init.eval.bind fun s =>
      (ProbOracleComp.runWith (closedCall M WZ Ref) Z (s, zeroExtend ρ (Wires.card O))).map
        fun ⟨reply, state, _⟩ => (reply, state) := by
  rw [QMachine.runState, ProbOracleComp.runWith_sample_bind, PMF.map_bind]
  refine congrArg _ (funext fun s => ?_)
  refine (congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_run_interpret
    ((M.host WZ).handle) (closedHandler (WZ ⊕ O)) Z s (zeroExtend ρ (Wires.card O)))).trans ?_
  rw [PMF.map_comp]
  rfl

/-- **`run` is a run against the closed calls**, from the machine's initial state. -/
theorem run_eq_closedCall
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    M.run Z ρ = M.init.eval.bind fun s =>
      (ProbOracleComp.runWith (closedCall M WZ Ref) Z (s, zeroExtend ρ (Wires.card O))).map
        Prod.fst := by
  rw [run_eq_map_runState, runState_eq_closedCall, PMF.map_bind]
  simp only [PMF.map_comp]
  rfl

/-- A device call of the program passes through the closed call, leaving the machine's state. -/
theorem closedCall_inl
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E) (op : QOp WZ)
    (st : M.State × DeviceState (Wires.card (WZ ⊕ O)) Ref Unit) :
    closedCall M WZ Ref (.inl op) st =
      (closedHandler (WZ ⊕ O) (.inl (op.map Function.Embedding.inl)) st.2).map
        fun x => (x.1, st.1, x.2) := by
  change PMF.map _ (ProbOracleComp.runWith _ (((M.host WZ).handle (.inl op)).run st.1) st.2) = _
  rw [host_handle_inl, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, PMF.map_comp]
  rfl

/-- A call lending `e` runs the activation, renamed by `resolve e`, against the closed device. -/
theorem closedCall_inr
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E) (i : ιE) (e : LE i ↪ WZ)
    (st : M.State × DeviceState (Wires.card (WZ ⊕ O)) Ref Unit) :
    closedCall M WZ Ref (.inr ⟨i, e⟩) st =
      (ProbOracleComp.runWith (closedHandler (WZ ⊕ O))
        (ProbOracleComp.simulate (wireMap (resolve e)) ((M.handle i).run st.1)) st.2).map
        fun ⟨⟨reply, state⟩, device⟩ => (reply, state, device) :=
  rfl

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
