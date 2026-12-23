/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Tactic.PolyTime.Engine

/-!
# Synthesizing polynomial-time certificates

Syntax-directed polynomial-time certificate lowering (`polytime`), replacing Aesop search and
Tidy-table filtering with deterministic `let`-sharing, local-certificate tuple matching,
`@[program_certificate]` eager-premise dispatch, bounded-growth loop rules, single-step
`@[fun_prop]` and `[aesop ... apply (rule_sets := [PolyTime])]` head dispatch, constant-record
projection reduction, and bounded leaf `fun_prop`.

## Main definitions

* `polytime`: prove a polynomial-time certificate using syntax-directed lowering.
* `Cslib.Tactic.prepareCertificateGoal`: the preparation shared by efficiency tactics.

## References

Adapted from Cslib/Tactic/PolyTime.lean on the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`; deterministic search consumes the canonical
plain calculus.
-/

public section

namespace Cslib.Tactic.PolyTime

open Turing.MultiTapeTM

attribute [program_certificate hlist]
  ComputableInPolyTime.anyWithInput ComputableInPolyTime.allWithInput
  ComputableInPolyTime.findWithInput
  ComputableInPolyTime.filterWithInput
  ComputableInPolyTime.mapWithInput ComputableInPolyTime.flatMapWithInput
  ComputableInPolyTime.countPWithInput
  ComputableInPolyTime.bitsGetElem?
  ComputableInPolyTime.mapToBitsWithInput
  ComputableInPolyTime.bitsFoldlWithInput
attribute [program_certificate] ComputableInPolyTime.bitsStrictMajorityWithInput

attribute [program_certificate hvalue]
  ComputableInPolyTime.optionElimWithInput
  ComputableInPolyTime.optionGetDWithInput
  ComputableInPolyTime.optionMapWithInput

attribute [program_certificate hvalues] ComputableInPolyTime.pi_update'
attribute [program_certificate]
  ComputableInPolyTime.bitsReverseWithInput ComputableInPolyTime.listReverseWithInput

attribute [program_certificate hcompute hbound]
  ComputableInPolyTime.foldlWithInput_of_bounded_growth
attribute [program_certificate hbound]
  ComputableInPolyTime.iterateWithInput_of_bounded_growth

namespace Internal

/-- Convert a unary natural certificate into a binary `encNat` certificate via `unary_to_binary`. -/
theorem plain_unary_to_binary {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime f encIn encNat :=
  ComputableInPolyTime.unary_to_binary.comp hf

/-- Unary lookup on a framed list, registered in `certificateExt` without adding a duplicate
`fun_prop` rule (`fun_prop` already has polymorphic `ComputableInPolyTime.getElem?` and
`bitsGetElem?`), so search resolves `hlist` (and therefore `encA`) before certifying option
eliminators without shadowing `bitsGetElem?` in `fun_prop`. -/
theorem plain_getElem?_list {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {list : γ → List α} {index : γ → ℕ}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hindex : ComputableInPolyTime index encIn encUnary) :
    ComputableInPolyTime (fun x => (list x)[index x]?) encIn (encSilentOption encA) :=
  ComputableInPolyTime.getElem? hlist hindex

open Lean Meta Elab Command in
local elab "register_plain_getElem?_list" : command => do
  let key ← liftTermElabM do
    forallTelescope (← getConstInfo ``plain_getElem?_list).type fun _ conclusion =>
      Cslib.Tactic.efficiencyKey conclusion
  Cslib.Tactic.certificateExt.add (key, ``plain_getElem?_list, #[`hlist]) .global

register_plain_getElem?_list

end Internal

/-- Prove a polynomial-time certificate via syntax-directed lowering.

`polytime [f, g]` first unfolds the definitions `f` and `g` in the goal. Before searching, every
form also replaces local encoding `let`s (`let E := encProd encUnary encBits`) by their values
and adds the certificates stored in fields of local structures, such as `S.encrypt_ppt` for a
scheme `S` or `h.guess` for an admissibility hypothesis `h`, as local facts. -/
syntax (name := polytimeTactic) "polytime" (" [" ident,* "]")? : tactic

open Lean Meta Elab Tactic in
/-- Elaborate `polytime`: prepare the goal without eager `let`-inlining, run syntax-directed
lowering under the encoding guard and raw-tidy boundary, and resolve dropped local-context or
encoding metavariables. -/
@[tactic polytimeTactic] meta def evalPolytime : Tactic := fun stx => do
  let hints := match stx with
    | `(tactic| polytime [$hints,*]) => hints.getElems
    | _ => #[]
  withMainContext do prepareCertificateGoal hints (zetaReduceGoal := false)
  let main ← getMainGoal
  let rest ← getGoals
  let rest := rest.tail!
  let lctxMVars ← main.withContext do
    let mut mvs : Array MVarId := #[]
    for decl in ← getLCtx do
      unless decl.isImplementationDetail do
        mvs := mvs ++ (← getMVars decl.type)
        if let some val := decl.value? then
          mvs := mvs ++ (← getMVars val)
    return mvs
  let hintRef ← IO.mkRef (none : Option (Nat × String))
  try
    V2.proveMainGoal main { hintRef? := some hintRef }
  catch ex =>
    if ex.isInterrupt || ex.isRuntime then throw ex
    if let some (_, hint) ← hintRef.get then
      throwError "polytime could not certify a subterm:\n  {hint}"
    else
      throw ex
  if ← V2.proofUsesGlobalRawTidy (mkMVar main) then
    throwError "polytime: proof referenced global raw tidy calculus"
  let targetMVars ← main.withContext do getMVars (← main.getType)
  for mv in lctxMVars ++ targetMVars do
    if !(← mv.isAssigned) then
      discard <| V2.tryResolveDroppedMVar mv
  setGoals rest

end Cslib.Tactic.PolyTime
