/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Languages.Probabilistic.Sum.Lift

/-!
# Stateless and finite-state oracle substitution

Library infrastructure (no cited result): specializes
`Cslib.Probability.IsOraclePPTOn.run_interpret_preprocess_open_of_state_le` and
`Cslib.Probability.IsOraclePPTOn.run_interpret_preprocess_of_state_le` to handlers with a finite
state type (`[Finite State]`) and to stateless open handlers (`OracleComp.interpret` and
`ProbOracleComp.simulate`).

Because the handler's own `IsOraclePPTOn` / `IsPPTOn` certificate supplies a polynomial bound on
reply lengths along every execution of an oracle-PPT program, neither finite-state nor stateless
open substitution requires a user-supplied `resources` polynomial, state-length bound, invariant,
or support case split.

## Main definitions

* `Cslib.Probability.encStatelessHandlerCall`: the encoded input of a stateless oracle handler.

## Main results

* `Cslib.Probability.IsOraclePPTOn.run_interpret_preprocess_open_of_finite`,
  `Cslib.Probability.IsOraclePPTOn.run_interpret_preprocess_of_finite`: open and closed stateful
  substitution for any `[Finite State]`, without a state bound, invariant, or reply-length bound.
* `Cslib.Probability.IsOraclePPTOn.interpret_preprocess_open`,
  `Cslib.Probability.IsOraclePPTOn.isOraclePPTOn_simulate`: stateless open substitution via
  `OracleComp.interpret` or `ProbOracleComp.simulate`, without a reply-length bound.
* `Cslib.Probability.IsOraclePPT.run_interpret_preprocess_open_of_finite`,
  `Cslib.Probability.IsOraclePPT.run_interpret_preprocess_of_finite`,
  `Cslib.Probability.IsOraclePPT.interpret_preprocess_open`,
  `Cslib.Probability.IsOraclePPT.isOraclePPTOn_simulate`: parameterized counterparts for
  `IsOraclePPT`.
-/

public section

namespace Cslib.Probability

open Turing.MultiTapeTM

variable {Operation External α β Caller State : Type} [DecidableEq Operation] [DecidableEq External]
  {source : α ↪ List Bool} {input : Caller ↪ List Bool} {output : β ↪ List Bool}
  {operationEncoding : Operation ↪ List Bool} {stateEncoding : State ↪ List Bool}

/-- The input of a stateless oracle handler: the caller's input, then the request (an operation
and its word). Each pair frames its first part, so this is
`encProd input (encProd operationEncoding encBits)`. -/
abbrev encStatelessHandlerCall {Caller Operation : Type} (input : Caller ↪ List Bool)
    (operationEncoding : Operation ↪ List Bool) : Caller × (Operation × List Bool) ↪ List Bool :=
  encProd input (encProd operationEncoding encBits)

/-- Open stateful substitution when `State` is finite, requiring no state bound, invariant, or
reply-length bound. -/
theorem IsOraclePPTOn.run_interpret_preprocess_open_of_finite [Finite State]
    {program : α → FunctionOracleComp Operation β}
    {handler : Caller → Operation × List Bool → State → FunctionOracleComp External
        (List Bool × State)}
    {prepare : Caller → α} {initial : Caller → State}
    (hprogram : IsOraclePPTOn source output program)
    (hprepare : ComputableInPolyTime prepare input source)
    (hhandler : IsOraclePPTOn (encHandlerCall input operationEncoding stateEncoding)
      (encProd encBits stateEncoding) fun ⟨caller, req, state⟩ => handler caller req state)
    (hinitial : ComputableInPolyTime initial input stateEncoding) :
    IsOraclePPTOn input (encProd output stateEncoding) (fun a =>
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n))) (handler a))
        (program (prepare a))).run (initial a)) := by
  let _ : Fintype State := Fintype.ofFinite State
  exact hprogram.run_interpret_preprocess_open_of_state_le hprepare hhandler hinitial
    (bound := fun _ => Finset.univ.sup fun s : State => (stateEncoding s).length)
    (PolyBounded.const _) fun _ s =>
      Finset.le_sup (f := fun s : State => (stateEncoding s).length) (Finset.mem_univ s)

/-- Closed `ProbComp` stateful substitution when `State` is finite, requiring no state bound,
invariant, or reply-length bound. -/
theorem IsOraclePPTOn.run_interpret_preprocess_of_finite [Finite State]
    {program : α → FunctionOracleComp Operation β}
    {handler : Caller → Operation × List Bool → State → ProbComp (List Bool × State)}
    {prepare : Caller → α} {initial : Caller → State}
    (hprogram : IsOraclePPTOn source output program)
    (hprepare : ComputableInPolyTime prepare input source)
    (hhandler : IsPPTOn (encHandlerCall input operationEncoding stateEncoding)
      (encProd encBits stateEncoding) fun ⟨caller, req, state⟩ => handler caller req state)
    (hinitial : ComputableInPolyTime initial input stateEncoding) :
    IsPPTOn input (encProd output stateEncoding) (fun a =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n)) (handler a))
        (program (prepare a))).run (initial a)) := by
  let _ : Fintype State := Fintype.ofFinite State
  exact hprogram.run_interpret_preprocess_of_state_le hprepare hhandler hinitial
    (bound := fun _ => Finset.univ.sup fun s : State => (stateEncoding s).length)
    (PolyBounded.const _) fun _ s =>
      Finset.le_sup (f := fun s : State => (stateEncoding s).length) (Finset.mem_univ s)

/-- Stateless open substitution via `OracleComp.interpret` without a user-supplied reply-length
bound: the handler's own `IsOraclePPTOn` certificate bounds replies along every execution. -/
theorem IsOraclePPTOn.interpret_preprocess_open
    {program : α → FunctionOracleComp Operation β}
    {handler : Caller → Operation × List Bool → FunctionOracleComp External (List Bool)}
    {prepare : Caller → α}
    (hprogram : IsOraclePPTOn source output program)
    (hprepare : ComputableInPolyTime prepare input source)
    (hhandler : IsOraclePPTOn (encStatelessHandlerCall input operationEncoding) encBits
      fun pair => handler pair.1 pair.2) :
    IsOraclePPTOn input output (fun a => OracleComp.interpret
      (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n)) (handler a))
      (program (prepare a))) := by
  have hlift : IsOraclePPTOn (encHandlerCall input operationEncoding encUnit)
      (encProd encBits encUnit)
      (fun ⟨caller, req, state⟩ => (·, state) <$> handler caller req) :=
    (hhandler.preprocess (input := encHandlerCall input operationEncoding encUnit)
      (prepare := fun p : Caller × (Operation × List Bool) × Unit => (p.1, p.2.1))
      (by dsimp only [encHandlerCall]; fun_prop)).map_with
      (f := fun (p : Caller × (Operation × List Bool) × Unit) reply => (reply, p.2.2))
      (by dsimp only [encHandlerCall]; fun_prop)
  convert (hprogram.run_interpret_preprocess_open_of_finite
    (handler := fun a req (state : Unit) => (·, state) <$> handler a req)
    hprepare hlift (.const ())).map (.fst output encUnit) using 1
  funext a
  rw [OracleComp.run_interpret_sumHandler_readOnly]
  simp only [Functor.map_map, id_map']

/-- Stateless open substitution via `ProbOracleComp.simulate` without a user-supplied reply-length
bound. -/
theorem IsOraclePPTOn.isOraclePPTOn_simulate
    {program : α → FunctionOracleComp Operation β}
    {handler : Caller → Operation × List Bool → FunctionOracleComp External (List Bool)}
    {prepare : Caller → α}
    (hprogram : IsOraclePPTOn source output program)
    (hprepare : ComputableInPolyTime prepare input source)
    (hhandler : IsOraclePPTOn (encStatelessHandlerCall input operationEncoding) encBits
      fun pair => handler pair.1 pair.2) :
    IsOraclePPTOn input output
      (fun a => ProbOracleComp.simulate (handler a) (program (prepare a))) := by
  simpa only [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret] using
    hprogram.interpret_preprocess_open hprepare hhandler

/-- Parameterized `IsOraclePPTOn.run_interpret_preprocess_open_of_finite`. -/
theorem IsOraclePPT.run_interpret_preprocess_open_of_finite [Finite State]
    {program : ℕ → List Bool → FunctionOracleComp Operation β}
    {handler : Caller → Operation × List Bool → State → FunctionOracleComp External
        (List Bool × State)}
    {prepare : Caller → ℕ × List Bool} {initial : Caller → State}
    (hprogram : IsOraclePPT output program)
    (hprepare : ComputableInPolyTime prepare input (encProd encUnary encBits))
    (hhandler : IsOraclePPTOn (encHandlerCall input operationEncoding stateEncoding)
      (encProd encBits stateEncoding) fun ⟨caller, req, state⟩ => handler caller req state)
    (hinitial : ComputableInPolyTime initial input stateEncoding) :
    IsOraclePPTOn input (encProd output stateEncoding) (fun a =>
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n))) (handler a))
        (program (prepare a).1 (prepare a).2)).run (initial a)) :=
  hprogram.on.run_interpret_preprocess_open_of_finite hprepare hhandler hinitial

/-- Parameterized `IsOraclePPTOn.run_interpret_preprocess_of_finite`. -/
theorem IsOraclePPT.run_interpret_preprocess_of_finite [Finite State]
    {program : ℕ → List Bool → FunctionOracleComp Operation β}
    {handler : Caller → Operation × List Bool → State → ProbComp (List Bool × State)}
    {prepare : Caller → ℕ × List Bool} {initial : Caller → State}
    (hprogram : IsOraclePPT output program)
    (hprepare : ComputableInPolyTime prepare input (encProd encUnary encBits))
    (hhandler : IsPPTOn (encHandlerCall input operationEncoding stateEncoding)
      (encProd encBits stateEncoding) fun ⟨caller, req, state⟩ => handler caller req state)
    (hinitial : ComputableInPolyTime initial input stateEncoding) :
    IsPPTOn input (encProd output stateEncoding) (fun a =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n)) (handler a))
        (program (prepare a).1 (prepare a).2)).run (initial a)) :=
  hprogram.on.run_interpret_preprocess_of_finite hprepare hhandler hinitial

/-- Parameterized `IsOraclePPTOn.interpret_preprocess_open`. -/
theorem IsOraclePPT.interpret_preprocess_open
    {program : ℕ → List Bool → FunctionOracleComp Operation β}
    {handler : Caller → Operation × List Bool → FunctionOracleComp External (List Bool)}
    {prepare : Caller → ℕ × List Bool}
    (hprogram : IsOraclePPT output program)
    (hprepare : ComputableInPolyTime prepare input (encProd encUnary encBits))
    (hhandler : IsOraclePPTOn (encStatelessHandlerCall input operationEncoding) encBits
      fun pair => handler pair.1 pair.2) :
    IsOraclePPTOn input output (fun a => OracleComp.interpret
      (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n)) (handler a))
      (program (prepare a).1 (prepare a).2)) :=
  hprogram.on.interpret_preprocess_open hprepare hhandler

/-- Parameterized `IsOraclePPTOn.isOraclePPTOn_simulate`. -/
theorem IsOraclePPT.isOraclePPTOn_simulate
    {program : ℕ → List Bool → FunctionOracleComp Operation β}
    {handler : Caller → Operation × List Bool → FunctionOracleComp External (List Bool)}
    {prepare : Caller → ℕ × List Bool}
    (hprogram : IsOraclePPT output program)
    (hprepare : ComputableInPolyTime prepare input (encProd encUnary encBits))
    (hhandler : IsOraclePPTOn (encStatelessHandlerCall input operationEncoding) encBits
      fun pair => handler pair.1 pair.2) :
    IsOraclePPTOn input output
      (fun a => ProbOracleComp.simulate (handler a) (program (prepare a).1 (prepare a).2)) :=
  hprogram.on.isOraclePPTOn_simulate hprepare hhandler

end Cslib.Probability
