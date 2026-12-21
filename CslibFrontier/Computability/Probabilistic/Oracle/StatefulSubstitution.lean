/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen

/-!
# Stateful oracle substitution for list-appending log and cache handlers

Library infrastructure (no cited result): specializes
`Cslib.Probability.IsOraclePPTOn.run_interpret_preprocess_open_of_bounded_growth` and
`Cslib.Probability.IsOraclePPTOn.run_interpret_preprocess_of_bounded_growth` to open and closed
stateful handlers whose state is a list `List Entry` encoded with `encList entryEncoding`, where
every supported call either leaves the list unchanged (reject / cache hit) or prepends one entry
`e :: log` whose encoded length is bounded by a `PolyBounded` function of the caller and request
alone. Because the handler's own `IsOraclePPTOn` / `IsPPTOn` certificate already bounds reply
lengths along every execution, no state invariant, computed `resources` polynomial, reply-length
bound, or per-caller list-delimiting arithmetic is needed.

## Main results

* `Cslib.Probability.IsOraclePPTOn.run_interpret_preprocess_open_of_cons_le`: open stateful
  substitution for `List Entry` handlers that either keep the list unchanged or prepend one
  polynomially bounded entry.
* `Cslib.Probability.IsOraclePPTOn.run_interpret_preprocess_of_cons_le`: closed `ProbComp`
  counterpart for `List Entry` handlers (applicable directly to `ProbOracleComp.runState` as well).
-/

public section

namespace Cslib.Probability

open Turing.MultiTapeTM

variable {Operation External α β Caller Entry : Type}
  [DecidableEq Operation] [DecidableEq External]
  {source : α ↪ List Bool} {input : Caller ↪ List Bool} {output : β ↪ List Bool}
  {operationEncoding : Operation ↪ List Bool} {entryEncoding : Entry ↪ List Bool}

/-- Open stateful substitution for a `List Entry` log/cache handler: each supported call either
leaves the list unchanged or prepends one entry of encoded length at most `entryBound a req.2`
for a `PolyBounded` function `entryBound`. Requires no state invariant, computed `resources`
polynomial, or reply-length bound. -/
theorem IsOraclePPTOn.run_interpret_preprocess_open_of_cons_le
    {program : α → FunctionOracleComp Operation β}
    {handler : Caller → Operation × List Bool → List Entry →
      FunctionOracleComp External (List Bool × List Entry)}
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
    {program : α → FunctionOracleComp Operation β}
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
