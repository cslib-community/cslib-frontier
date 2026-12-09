/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen

/-!
# Stateful oracle substitution for `runState` and list-appending handlers

Library infrastructure (no cited result): specializes
`Cslib.Probability.IsOraclePPTOn.run_interpret_preprocess_open_of_bounded_growth` and
`Cslib.Probability.IsOraclePPTOn.run_interpret_preprocess_of_bounded_growth` to two recurring
stateful-handler patterns in cryptographic reductions:

1. **Bounded-growth `ProbOracleComp.runState` runs:** closed stateful oracle executions written
   with `ProbOracleComp.runState`, requiring only a `PolyBounded` per-call encoded-state increment
   (no computed `resources` polynomial and no reply-length bound), completing the
   `CslibFrontier.Computability.Probabilistic.Oracle.RunState` interface.
2. **List-appending log and cache handlers (`of_cons_le`):** open and closed handlers whose state
   is a list `List Entry` encoded with `encList entryEncoding`, where every supported call either
   leaves the list unchanged (reject / cache hit) or prepends one entry `e :: log` whose encoded
   length is bounded by a `PolyBounded` function of the caller and request alone. Because the
   handler's own `IsOraclePPTOn` / `IsPPTOn` certificate already bounds reply lengths along every
   execution, no state invariant, computed `resources` polynomial, reply-length bound, or per-caller
   `encList_cons` / `length_delimit` calculation is needed.

## Main results

* `Cslib.Probability.IsOraclePPTOn.isPPTOn_runState_of_bounded_growth`: closed
  `ProbOracleComp.runState` substitution under polynomially bounded additive state growth, without a
  reply-length bound.
* `Cslib.Probability.IsOraclePPTOn.run_interpret_preprocess_open_of_cons_le`: open stateful
  substitution for `List Entry` handlers that either keep the list unchanged or prepend one
  polynomially bounded entry.
* `Cslib.Probability.IsOraclePPTOn.run_interpret_preprocess_of_cons_le`: closed `ProbComp`
  counterpart for `List Entry` handlers (applicable directly to `ProbOracleComp.runState` as well).
-/

public section

namespace Cslib.Probability

open Turing.MultiTapeTM

variable {Operation External α β Caller State Entry : Type}
  [DecidableEq Operation] [DecidableEq External]
  {source : α ↪ List Bool} {input : Caller ↪ List Bool} {output : β ↪ List Bool}
  {operationEncoding : Operation ↪ List Bool} {stateEncoding : State ↪ List Bool}
  {entryEncoding : Entry ↪ List Bool}

/-- Running an oracle-PPT program via `ProbOracleComp.runState` against an efficient stateful
`ProbComp` oracle is closed PPT under polynomially bounded additive state growth, without a
computed `resources` function or a reply-length bound. -/
theorem IsOraclePPTOn.isPPTOn_runState_of_bounded_growth
    {program : α → WordOracleComp Operation β}
    {oracle : Caller → Operation × List Bool → StateT State ProbComp (List Bool)}
    {prepare : Caller → α} {initial : Caller → State}
    {growth : Caller → List Bool → ℕ}
    (hprogram : IsOraclePPTOn source output program)
    (hprepare : ComputableInPolyTime prepare input source)
    (horacle : IsPPTOn (encHandlerCall input operationEncoding stateEncoding)
      (encProd encBits stateEncoding)
      fun ⟨caller, request, state⟩ => oracle caller request state)
    (hinitial : ComputableInPolyTime initial input stateEncoding)
    (invariant : Caller → State → Prop) (hinit : ∀ a, invariant a (initial a))
    (hgrowth : PolyBounded (fun pair : Caller × List Bool => (encProd input encBits pair).length)
      fun ⟨a, w⟩ => growth a w)
    (hpreserve : ∀ a request state, invariant a state →
      ∀ result ∈ (ProbComp.eval (oracle a request state)).support,
        invariant a result.2 ∧
          (stateEncoding result.2).length ≤ (stateEncoding state).length + growth a request.2) :
    IsPPTOn input (encProd output stateEncoding)
      (fun a => ((program (prepare a)).runState (oracle a)).run (initial a)) :=
  hprogram.run_interpret_preprocess_of_bounded_growth
    (handler := fun a request => oracle a request) hprepare horacle hinitial invariant hinit
    hgrowth hpreserve

/-- Open stateful substitution for a `List Entry` log/cache handler: each supported call either
leaves the list unchanged or prepends one entry of encoded length at most `entryBound a req.2`
for a `PolyBounded` function `entryBound`. Requires no state invariant, computed `resources`
polynomial, or reply-length bound. -/
theorem IsOraclePPTOn.run_interpret_preprocess_open_of_cons_le
    {program : α → WordOracleComp Operation β}
    {handler : Caller → Operation × List Bool → List Entry →
      WordOracleComp External (List Bool × List Entry)}
    {prepare : Caller → α} {initial : Caller → List Entry}
    {entryBound : Caller → List Bool → ℕ}
    (hprogram : IsOraclePPTOn source output program)
    (hprepare : ComputableInPolyTime prepare input source)
    (hhandler : IsOraclePPTOn (encHandlerCall input operationEncoding (encList entryEncoding))
      (encProd encBits (encList entryEncoding))
      fun ⟨caller, req, log⟩ => handler caller req log)
    (hinitial : ComputableInPolyTime initial input (encList entryEncoding))
    (hentryBound : PolyBounded
      (fun pair : Caller × List Bool => (encProd input encBits pair).length)
      fun ⟨a, w⟩ => entryBound a w)
    (hstep : ∀ a req log, ∀ result ∈ OracleComp.support (handler a req log),
      result.2 = log ∨
        ∃ e, result.2 = e :: log ∧ (entryEncoding e).length ≤ entryBound a req.2) :
    IsOraclePPTOn input (encProd output (encList entryEncoding)) (fun a =>
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n))) (handler a))
        (program (prepare a))).run (initial a)) := by
  refine hprogram.run_interpret_preprocess_open_of_bounded_growth hprepare hhandler hinitial
    (fun _ _ => True) (fun _ => trivial)
    (growth := fun a w => 2 * entryBound a w + 2) (by growth_poly)
    fun a req log _ result hresult => ⟨trivial, ?_⟩
  rcases hstep a req log result hresult with heq | ⟨e, heq, hlen⟩
  · rw [heq]; exact Nat.le_add_right _ _
  · rw [heq]; enc_len [hlen]

/-- Closed `ProbComp` stateful substitution for a `List Entry` log/cache handler: each supported
call either leaves the list unchanged or prepends one entry of encoded length at most
`entryBound a req.2` for a `PolyBounded` function `entryBound`. Applies directly to
`ProbOracleComp.runState` runs as well. -/
theorem IsOraclePPTOn.run_interpret_preprocess_of_cons_le
    {program : α → WordOracleComp Operation β}
    {handler : Caller → Operation × List Bool → List Entry → ProbComp (List Bool × List Entry)}
    {prepare : Caller → α} {initial : Caller → List Entry}
    {entryBound : Caller → List Bool → ℕ}
    (hprogram : IsOraclePPTOn source output program)
    (hprepare : ComputableInPolyTime prepare input source)
    (hhandler : IsPPTOn (encHandlerCall input operationEncoding (encList entryEncoding))
      (encProd encBits (encList entryEncoding))
      fun ⟨caller, req, log⟩ => handler caller req log)
    (hinitial : ComputableInPolyTime initial input (encList entryEncoding))
    (hentryBound : PolyBounded
      (fun pair : Caller × List Bool => (encProd input encBits pair).length)
      fun ⟨a, w⟩ => entryBound a w)
    (hstep : ∀ a req log, ∀ result ∈ (ProbComp.eval (handler a req log)).support,
      result.2 = log ∨
        ∃ e, result.2 = e :: log ∧ (entryEncoding e).length ≤ entryBound a req.2) :
    IsPPTOn input (encProd output (encList entryEncoding)) (fun a =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n)) (handler a))
        (program (prepare a))).run (initial a)) := by
  refine hprogram.run_interpret_preprocess_of_bounded_growth hprepare hhandler hinitial
    (fun _ _ => True) (fun _ => trivial)
    (growth := fun a w => 2 * entryBound a w + 2) (by growth_poly)
    fun a req log _ result hresult => ⟨trivial, ?_⟩
  rcases hstep a req log result hresult with heq | ⟨e, heq, hlen⟩
  · rw [heq]; exact Nat.le_add_right _ _
  · rw [heq]; enc_len [hlen]

end Cslib.Probability
