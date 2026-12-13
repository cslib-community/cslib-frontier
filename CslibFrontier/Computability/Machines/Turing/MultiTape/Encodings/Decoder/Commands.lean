/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Inductive
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public meta import Lean.Elab.Command

/-!
# Declaration commands for total structure and inductive decoders

Complements `enc_structure` and `enc_inductive` with declaration commands deriving total
`Turing.MultiTapeTM.Decoder`s and right-nested sum `Equiv`s directly from field decoders, without
repeating field tuples, projection chains, or manual `.map` / `.mapEquiv` boilerplate.

## Declaration commands

* `dec_enc%`: extract the underlying encoding `α ↪ List Bool` from a term `d : Decoder enc`.
* `dec_structure`: invoke `enc_structure` and declare its matching total `Decoder` (forwarding
  optional explicit `(p : T)` parameters to both).
* `dec_inductive`: invoke `enc_inductive` and declare its right-nested sum `Equiv`, matching total
  `Decoder`, and `@[simp] *_toSum_symm` bridge.
-/

public meta section

namespace Turing.MultiTapeTM

open Lean Elab Command Term Meta

/-- Extract the underlying encoding `enc : α ↪ List Bool` from a term `d : Decoder enc`. -/
syntax (name := decEncTerm) "dec_enc%" term:max : term

/-- Elaborator for `dec_enc%`. -/
@[term_elab decEncTerm] def elabDecEncTerm : TermElab := fun stx _ => do
  let `(dec_enc% $d) := stx | throwUnsupportedSyntax
  let dExpr ← Term.elabTerm d none; Term.synthesizeSyntheticMVarsNoPostponing
  let dTy ← whnf (← instantiateMVars (← inferType dExpr))
  let some (_, enc) := dTy.app2? ``Turing.MultiTapeTM.Decoder |
    throwErrorAt d "dec_enc%: expected a `Turing.MultiTapeTM.Decoder`, got{indentExpr dTy}"
  Core.betaReduce enc

private def foldRight (empty : MacroM Term) (comb : Term → Term → MacroM Term)
    (xs : Array Term) : MacroM Term := if xs.isEmpty then empty else xs.pop.foldrM comb xs.back!

private def freshIdent (base : Name) : CommandElabM Ident := do
  return mkIdent (← withFreshMacroScope <| MonadQuotation.addMacroScope base)

/-- Declare `enc_structure encName` and its total `Decoder` `decName` from field decoders,
forwarding optional explicit parameters `(p : T)` to both `encName` and `decName`. -/
syntax (name := decStructureCmd) (docComment)? (visibility)?
  "dec_structure " ident ident (" (" ident " : " term ")")* " : " term " where "
  (ident " : " term:max),+ : command

/-- Elaborator for `dec_structure`. -/
@[command_elab decStructureCmd] def elabDecStructure : CommandElab := fun stx => do
  let `($[$doc:docComment]? $[$vis?:visibility]?
      dec_structure $encName:ident $decName:ident $[($ps:ident : $pts:term)]* : $S:term where
      $[$fs:ident : $ds:term],*) := stx | throwUnsupportedSyntax
  let (pts, fs, ds) := (pts.map (⟨·⟩ : _ → Term), fs.map (⟨·⟩ : _ → Ident), ds.map (⟨·⟩ : _ → Term))
  let vis : TSyntax ``Lean.Parser.Command.visibility ← match vis? with
    | some v => pure v
    | none => `(visibility| public)
  let isPriv := match vis with | `(visibility| private) => true | _ => false
  let encFields ← ds.mapM fun d => `(dec_enc% $d)
  elabCommand (← `($[$doc]? $vis:visibility enc_structure $encName
    $[($ps:ident : $pts:term)]* : $S where
    $[$fs:ident : ($encFields:term)],*))
  let params ← ps.zip pts |>.mapM fun (p, t) => `(bracketedBinder| ($p:ident : $t))
  let encTerm : Term := Syntax.mkApp encName (ps.map (fun p => (⟨p.raw⟩ : Term)))
  let encRef : Term ← `(($encTerm : $S ↪ List Bool))
  let (n, p, s) := (fs.size, ← freshIdent `p, ← freshIdent `s)
  let comps ← (Array.range n).mapM fun i => do
    let mut t : Term := p; for _ in [0:i] do t ← `(($t).2)
    if i + 1 < n then `(($t).1) else pure t
  let reads := fs.map fun f => (⟨mkNode ``Lean.Parser.Term.proj #[s, mkAtom ".", f]⟩ : Term)
  let toTuple ← liftMacroM <| foldRight `(()) (fun a b => `(($a, $b))) reads
  let pairDec ← liftMacroM <| foldRight `(Turing.MultiTapeTM.Decoder.unit)
    (fun a b => `(Turing.MultiTapeTM.Decoder.pair $a $b)) ds
  let body ← `(($pairDec).map (fun $p => { $[$fs:ident := $comps],* })
    (fun $s => $toTuple) (fun _ => rfl) fun _ => rfl)
  if isPriv then
    elabCommand (← `($vis:visibility def $decName $params* :
      Turing.MultiTapeTM.Decoder $encRef := $body))
  else
    elabCommand (← `(@[expose] $vis:visibility def $decName $params* :
      Turing.MultiTapeTM.Decoder $encRef := $body))
    addDocStringCore ((← getCurrNamespace) ++ decName.getId) s!"Total decoder for `{encName}`."

private def injectSum (t : Term) (i n : Nat) : MacroM Term := do
  let mut r := t; if i + 1 < n then r ← `(Sum.inl $r)
  for _ in [0:i] do r ← `(Sum.inr $r)
  return r

/-- Declare `enc_inductive encName`, sum `equivName`, total `Decoder` `decName`, and simp lemma. -/
syntax (name := decInductiveCmd) (docComment)?
  "dec_inductive " ident ident ident " : " ident " where" (" | " ident (" : " term:max,+)?)+ :
  command

/-- Elaborator for `dec_inductive`. -/
@[command_elab decInductiveCmd] def elabDecInductive : CommandElab := fun stx => do
  let `($[$doc:docComment]? dec_inductive $encName:ident $decName:ident $equivName:ident :
      $T:ident where $[ | $cs:ident $[: $dss,*]?]*) := stx | throwUnsupportedSyntax
  let n := cs.size
  let decss := dss.map fun o => (o.map fun xs => xs.getElems.map (⟨·⟩ : _ → Term)).getD #[]
  let encOpt ← decss.mapM fun ds => if ds.isEmpty then return none else
    return some (Syntax.TSepArray.ofElems (← ds.mapM fun d => `(term| (dec_enc% $d))))
  elabCommand (← `($[$doc]? enc_inductive $encName : $T where $[ | $cs:ident $[: $encOpt,*]?]*))
  let toSum := mkIdent (encName.getId.appendAfter "_toSum")
  let elimName := mkIdent (encName.getId.appendAfter "_elim")
  elabCommand (← `(attribute [nolint defsWithUnderscore] $toSum $elimName))
  let sumTy ← liftTermElabM do
    let some c := (← getEnv).find? ((← getCurrNamespace) ++ toSum.getId) |
      throwError "dec_inductive: missing `{toSum}`"
    let .forallE _ _ body _ ← whnfR (← instantiateMVars c.type) |
      throwError "dec_inductive: unexpected type for `{toSum}`"
    PrettyPrinter.delab body
  let mkTuple := foldRight `(()) (fun a b => `(($a, $b)))
  let invAlts ← (Array.range n).mapM fun i => do
    let xs ← (Array.range decss[i]!.size).mapM fun j => freshIdent (Name.mkSimple s!"x{j}")
    let pat ← liftMacroM do
      let inner ← if xs.isEmpty then `(_) else mkTuple xs
      injectSum inner i n
    let rhs : Term := Syntax.mkApp (mkIdent (T.getId ++ cs[i]!.getId)) xs
    `(Lean.Parser.Term.matchAltExpr| | $pat => $rhs)
  let rightAlts ← liftMacroM <| (Array.range n).mapM fun i => do
    let wilds ← (Array.range decss[i]!.size).mapM fun _ => `(_)
    `(Lean.Parser.Term.matchAltExpr| | $(← injectSum (← mkTuple wilds) i n) => rfl)
  elabCommand (← `(@[expose] public def $equivName : $T ≃ $sumTy where
    toFun := $toSum
    invFun := fun $invAlts:matchAlt*
    left_inv x := by cases x <;> rfl
    right_inv := fun $rightAlts:matchAlt*))
  addDocStringCore ((← getCurrNamespace) ++ equivName.getId) s!"Sum equivalence for `{T}`."
  let payDecs ← liftMacroM <| decss.mapM <| foldRight `(Turing.MultiTapeTM.Decoder.unit)
    (fun a b => `(Turing.MultiTapeTM.Decoder.pair $a $b))
  let sumDec ← liftMacroM <| foldRight `(Turing.MultiTapeTM.Decoder.unit)
    (fun a b => `(Turing.MultiTapeTM.Decoder.sum $a $b)) payDecs
  elabCommand (← `(@[expose] public def $decName : Turing.MultiTapeTM.Decoder $encName :=
    ($sumDec).mapEquiv $equivName))
  addDocStringCore ((← getCurrNamespace) ++ decName.getId) s!"Total decoder for `{encName}`."
  let symmApply := mkIdent (encName.getId.appendAfter "_toSum_symm")
  elabCommand (← `(@[simp] public theorem $symmApply (a : $sumTy) :
      $toSum (($equivName).symm a) = a := ($equivName).apply_symm_apply a))
  addDocStringCore ((← getCurrNamespace) ++ symmApply.getId)
    s!"Applying `{toSum}` to `{equivName}.symm a` returns `a`."

end Turing.MultiTapeTM

end
