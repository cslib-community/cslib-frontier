/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ConcreteSupplier
public import CslibFrontier.Computability.TreeEval.Ary.Packed.RawControllerQuery

/-!
# A fixed native evaluator with concrete same-input suppliers

The uniform raw evaluator calls the concrete node and gate-vector suppliers on its original
read-only input. Its fixed template contains only zero metadata and empty storage. Actual runtime
parameters and an actual register bank are supplied through `runFrom`; computing that initial
bank remains a separate obligation. No input word, tree or supplier oracle is captured by the
machine definition. All five native components reuse the existing raw-controller calculus.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.ConcreteEvaluator

open MultiTapeTM Cslib.TreeEval.Ary.Packed
open QueryReplay

variable {k s : ℕ} {Q : Type}

/-- An active raw evaluator or one suspended evaluator paired with its concrete supplier. -/
abbrev State (k : ℕ) (Q : Type) :=
  RawController.Query.Context ConcreteSupplier.Context ⊕
    (RawController.Query.Context ConcreteSupplier.Context × GateReply.State k Q)

/-- A fixed empty halted template, independent of runtime inputs and evaluator parameters. -/
@[expose] def template : RawController.Query.Context ConcreteSupplier.Context :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨[], [], none⟩⟩

/-- The raw evaluator with concrete node and gate-vector calls on the same original input. -/
@[expose] noncomputable def machine (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    QueryMachine (State k Q) :=
  RawController.Query.machine template (GateReply.machine M e)
    (ConcreteSupplier.start M e) GateReply.answer

variable [Finite Q]

/-- Reuse the raw caller/callee encoding, charging every stored bank, stack and supplier state. -/
@[expose] noncomputable def encState : State k Q ↪ List Bool :=
  RawController.Query.encMachineState ConcreteSupplier.encContext
    (GateReply.encState (k := k) (Q := Q))

/-- Native linear-space certificates for all five components of `machine`. -/
theorem machine_linearSpace (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    (machine M e).LinearSpace encState := by
  have hreply := GateReply.machine_linearSpace M e
  exact
    { query := RawController.Query.machine_query_inSpace _ _ _ _ _ _
        hreply.query (ConcreteSupplier.start_inSpace M e)
      next := RawController.Query.machine_next_inSpace _ _ _ _ _ _
        hreply.next hreply.halted (ConcreteSupplier.start_inSpace M e) GateReply.answer_inSpace
      emit := RawController.Query.machine_emit_inSpace _ _ _ _ _ _
        (ConcreteSupplier.start_inSpace M e)
      halted := RawController.Query.machine_halted_inSpace _ _ _ _ _ _
      finish := RawController.Query.machine_finish_inSpace _ _ _ _ _ _ }

end Turing.MultiTapePTM.BlockComputation.ConcreteEvaluator
