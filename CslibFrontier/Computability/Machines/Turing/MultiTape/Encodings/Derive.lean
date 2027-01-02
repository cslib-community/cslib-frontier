/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Inductive
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public meta import Lean.ScopedEnvExtension

/-!
# Policy-driven structure and inductive encoding derivation

Structures use `enc_structure` in declaration order. Each field is in scope for resolving later
field types. Rules taking families of embeddings (such as `encSigma`) resolve their fibers with
the index in scope.

`derive_encoding eT (p : P) : T p` inspects constructors in declaration order, identifies direct
recursion, and calls the checked `enc_inductive` generator. It adds no serializer or proof
pipeline. The selected embeddings determine exactly the explicit command's words and public API.

There are no default field encodings. Open a named policy or register embeddings with
`@[scoped encoding_rule]`. An embedding supplied as a local parameter takes precedence; two
matching local embeddings are an error. Otherwise exactly one active registered rule must apply.
Rule parameters are inferred from the field type; unresolved embedding parameters are resolved
recursively, and instance parameters use Lean's instance synthesis. Other uninferred parameters,
cyclic searches, missing rules and multiple applicable rules are errors. Rules have no priorities.
The attribute accepts only local and scoped registrations on public embeddings.
Successful derivations register their embedding scoped to their namespace.
Importing alone does not activate scoped entries; `open scoped N` activates namespace `N`.

This command generates public declarations and requires a public target inductive and public
encoding rules. It otherwise has the explicit generator's support boundary: small result types,
uniform parameters and ordinary direct recursion. It checks structure and resolves every scalar
field before generation. List all type, value and encoding parameters explicitly before the
colon; ambient section parameters used by a derivation must be listed there too.
Keep `enc_inductive` for complete control over individual fields.
Registered embeddings supply neither bit decoders nor certificates for arbitrary recursion;
generated bit decoders still take explicit `PartialDecoder` witnesses.
-/

public meta section

namespace Turing.MultiTapeTM

open Lean Elab Command Term Meta

namespace Internal

/-- Active named encoding choices, using Lean's standard local/scoped extension semantics. -/
private initialize encodingRules : SimpleScopedEnvExtension Name (Array Name) ←
  registerSimpleScopedEnvExtension {
    initial := #[]
    addEntry := fun entries name => if entries.contains name then entries else entries.push name
  }

private def encodingDomain? (type : Expr) : MetaM (Option Expr) := do
  let type ← whnf type
  let some (domain, codomain) := type.app2? ``Function.Embedding | return none
  if ← isDefEq codomain (← mkAppM ``List #[mkConst ``Bool]) then return some domain
  return none

end Internal

/-- An explicit field-encoding choice for `derive_encoding`. Use `scoped` for an opt-in namespace
policy or `local` for a section. The public declaration returns an embedding into `List Bool`,
possibly after parameters. Matching never uses declaration order or a priority to resolve
ambiguity. -/
syntax (name := encodingRuleAttr) "encoding_rule" : attr

initialize registerBuiltinAttribute {
  name := `encodingRuleAttr
  descr := "an explicit encoding choice for policy-driven inductive derivation"
  applicationTime := .afterCompilation
  add := fun name _ kind => do
    if kind == .global then
      throwError "encoding_rule: global registration is not supported; use local or scoped"
    if isPrivateName name then
      throwError "encoding_rule: registered embeddings must be public; use local or scoped \
        registration to limit their activation"
    MetaM.run' <| forallTelescopeReducing (← getConstInfo name).type fun _ result => do
      unless (← Internal.encodingDomain? result).isSome do
        throwError "encoding_rule: expected an embedding into List Bool, possibly after parameters"
    Internal.encodingRules.add name kind
}

namespace Internal

private partial def resolveEncoding (domain : Expr) (visited : Array Expr := #[]) : MetaM Expr :=
    withIncRecDepth do
  let domain ← whnf (← instantiateMVars domain)
  if domain.hasMVar then
    throwError "derive_encoding: encoding domain has uninferred parameters: {domain}"
  if visited.contains domain then
    throwError "derive_encoding: cyclic encoding rules for {domain}"
  let expected ← mkAppM ``Function.Embedding #[domain, ← mkAppM ``List #[mkConst ``Bool]]
  let initial ← saveState
  let mut locals : Array (Expr × Meta.SavedState) := #[]
  for localDecl in ← getLCtx do
    if localDecl.isImplementationDetail then continue
    initial.restore
    if ← isDefEq localDecl.type expected then
      locals := locals.push (localDecl.toExpr, ← saveState)
  initial.restore
  if locals.size > 1 then
    throwError "derive_encoding: ambiguous local encodings for {domain}: \
      {locals.map (·.1)}; use enc_inductive to choose each field explicitly"
  if let some (choice, state) := locals[0]? then
    state.restore
    return choice
  let mut choices : Array (Name × Expr × Meta.SavedState) := #[]
  let mut failures : Array String := #[]
  for name in encodingRules.getState (← getEnv) do
    initial.restore
    let constant ← mkConstWithFreshMVarLevels name
    let (arguments, binders, result) ← forallMetaTelescopeReducing (← inferType constant)
    unless ← isDefEq result expected do continue
    try
      for argument in arguments, binder in binders do
        let argument ← instantiateMVars argument
        unless argument.isMVar do continue
        let type ← instantiateMVars (← inferType argument)
        if binder.isInstImplicit then
          argument.mvarId!.assign (← synthInstance type)
        else
          let encoding ← forallTelescopeReducing type fun indices result => do
            let some fieldType ← encodingDomain? result |
              throwError "uninferred rule parameter of type {type}"
            mkLambdaFVars indices (← resolveEncoding fieldType (visited.push domain))
          argument.mvarId!.assign encoding
      let expression ← instantiateMVars (mkAppN constant arguments)
      if expression.hasMVar then throwError "uninferred rule parameters"
      choices := choices.push (name, expression, ← saveState)
    catch error =>
      failures := failures.push s!"{name}: {← error.toMessageData.toString}"
  initial.restore
  if choices.size > 1 then
    throwError "derive_encoding: ambiguous registered encodings for {domain}: \
      {choices.map (·.1)}; activate one policy or use enc_inductive"
  if let some (_, expression, state) := choices[0]? then
    state.restore
    return expression
  throwError "derive_encoding: no encoding rule for {domain}; supply a local embedding, \
    activate a scoped encoding_rule, or use enc_inductive\
    {indentD ("\n".intercalate failures.toList)}"

private def checkParameters (command : String) (T : Term) (declared : Array Expr)
    (expression : Expr) :
    TermElabM Unit := do
  for localDecl in ← getLCtx do
    if expression.containsFVar localDecl.fvarId && !declared.contains localDecl.toExpr then
      throwErrorAt T "{command}: list parameter `{localDecl.userName}` explicitly \
        before the colon"

private def structureFields? (T : Term) (ps : Array Ident) :
    CommandElabM (Option (Term × Array Ident × Array Term)) := runTermElabM fun _ =>
    Term.withoutErrToSorry do
  let (target, info) ← inspectInductiveTarget T
  let s := info.name
  let levels := target.getAppFn.constLevels!
  let env ← getEnv
  unless isStructure env s do return none
  if isPrivateName s then throwErrorAt T "derive_encoding: target structure must be public"
  let declared ← ps.mapM fun (p : Ident) => Term.elabTerm p none
  checkParameters "derive_encoding" T declared target
  for p in declared do checkParameters "derive_encoding" T declared (← inferType p)
  let names := getStructureFields env s
  if isClass env s then throwErrorAt T "derive_encoding: classes are not supported"
  -- The inductive generator handles the empty product as a nullary constructor.
  if names.isEmpty then return none
  let ctor := getStructureCtor env s
  let type ← inferType (mkAppN (mkConst ctor.name levels) target.getAppArgs)
  let rec loop (fields : List Name) (type : Expr) (locals : Array Expr) (es : Array Term) :
      TermElabM (Array Term) := do
    let name :: rest := fields | return es
    let .forallE _ domain body bi ← whnf type | throwUnsupportedSyntax
    unless bi.isExplicit do
      throwErrorAt T "derive_encoding: implicit or instance field `{name}` is not supported"
    if ← isProp domain then
      throwErrorAt T "derive_encoding: proof field `{name}` is not supported"
    let encoding ← resolveEncoding domain
    checkParameters "derive_encoding" T locals encoding
    let e ← PrettyPrinter.delab encoding
    let es := es.push (← `(($e)))
    withLocalDeclD name domain fun x =>
      loop rest (body.instantiate1 x) (locals.push x) es
  let es ← loop names.toList type declared #[]
  return some (← PrettyPrinter.delab target, names.map mkIdent, es)

end Internal

/-- Derive and register an encoding using the active explicit policy. Structures use
`enc_structure`, including for dependent fields. For other inductives the parameters and
generated public interface agree with `enc_inductive`. Constructors and recursion are inferred. -/
syntax (name := deriveEncoding) (docComment)? "derive_encoding " ident
  (" (" ident " : " term ")")* " : " term : command

/-- Resolve the explicit field policy before invoking the checked inductive encoding generator. -/
@[command_elab deriveEncoding] def elabDeriveEncoding : CommandElab := fun stx => do
  let `($[$doc:docComment]? derive_encoding $eT:ident $[($ps:ident : $pts:term)]* : $T:term) := stx
    | throwUnsupportedSyntax
  if (← getCurrNamespace).isAnonymous then
    throwErrorAt eT "derive_encoding: declare the encoding inside a namespace for scoped rules"
  let params ← ps.zip pts |>.mapM fun (p, t) => `(bracketedBinder| ($p:ident : $t))
  elabCommand (← `(section))
  let generate ← try
    if !params.isEmpty then elabCommand (← `(variable $params*))
    if let some (target, fs, es) ← Internal.structureFields? T ps then
      let cmd ← `($[$doc:docComment]? enc_structure $eT:ident $[($ps:ident : $pts:term)]* :
        $target where $[$fs:ident : $es:term],*)
      pure (elabCommand cmd)
    else
      let (cs, encss, bareType?) ← deriveInductive T ps
      if let some bareType := bareType? then
        let fields : Array (Option (Syntax.TSepArray `term ",")) := encss.map fun es =>
          if es.isEmpty then none else some (Syntax.TSepArray.ofElems es)
        let cmd ← `($[$doc:docComment]? enc_inductive $eT:ident : $bareType:ident where
          $[ | $cs:ident $[: $fields:term,*]?]*)
        pure (elabCommand cmd)
      else
        pure (Internal.elabRecursiveInductive doc eT ps (pts.map (⟨·⟩)) T cs encss)
  finally
    elabCommand (← `(end))
  generate
  elabCommand (← `(attribute [scoped encoding_rule] $eT:ident))
where
  deriveInductive (T : Term) (ps : Array Ident) :
      CommandElabM (Array Ident × Array (Array Term) × Option Ident) := do
    let checked ← Internal.inspectRecursiveInductive T
    if isPrivateName checked.typeName then
      throwErrorAt T "derive_encoding: target inductive type must be public"
    let .inductInfo info ← getConstInfo checked.typeName | throwUnsupportedSyntax
    if info.ctors.isEmpty then
      throwErrorAt T "derive_encoding: inductive types without constructors are not supported"
    let cs := info.ctors.toArray.map fun name =>
      mkIdent (name.replacePrefix checked.typeName .anonymous)
    let encss ← runTermElabM fun _ => Term.withoutErrToSorry do
      let declared ← ps.mapM fun (parameter : Ident) => Term.elabTerm parameter none
      let checkParameters := Internal.checkParameters "derive_encoding" T declared
      checkParameters (← Term.elabTerm T none)
      for parameter in declared do checkParameters (← inferType parameter)
      checked.fieldTypes.zip checked.recursiveFields |>.mapM fun (types, flags) =>
        types.zip flags |>.mapM fun (type, recursive) => do
          if recursive then return ← `(_)
          let domain ← Term.elabTerm type none
          Term.synthesizeSyntheticMVarsNoPostponing
          let encoding ← Internal.resolveEncoding domain
          checkParameters encoding
          PrettyPrinter.delab encoding
    let bareType? := if ps.isEmpty && info.numParams == 0 &&
        !checked.recursiveFields.any (·.any id) then some (mkIdent checked.typeName) else none
    pure (cs, encss, bareType?)

/-- Derive a function table over a nonrecursive uniform inductive.
`derive_table_encoding encEdge (n : ℕ) (α : Type) (e : α ↪ List Bool) : Edge n → α`
stores one curried table per constructor, in declaration order, using the active policy on
each curried function type. A nullary constructor stores just one value. Constructor arguments
must be explicit and independent of one another. Implicit parameters may precede the explicit
ones. The result is a scoped encoding rule. -/
syntax (name := deriveTableEncoding) (docComment)? "derive_table_encoding " ident
  (" {" ident " : " term "}")* (" (" ident " : " term ")")* " : " term:26 " → " term : command

/-- Resolve each constructor's table encoding and prove injectivity by cases on the index. -/
@[command_elab deriveTableEncoding] def elabDeriveTableEncoding : CommandElab := fun stx => do
  let `($[$doc:docComment]? derive_table_encoding $eT:ident
      $[{$is:ident : $its:term}]* $[($ps:ident : $pts:term)]* :
      $T:term → $value:term) := stx | throwUnsupportedSyntax
  if (← getCurrNamespace).isAnonymous then
    throwErrorAt eT "derive_table_encoding: declare the encoding inside a namespace"
  let params ← ps.zip pts |>.mapM fun (p, t) => `(bracketedBinder| ($p:ident : $t))
  let implicitParams ← is.zip its |>.mapM fun (p, t) => `(bracketedBinder| {$p:ident : $t})
  let params := implicitParams ++ params
  let ps : Array Ident := (is ++ ps).map (⟨·⟩)
  elabCommand (← `(section))
  let (ctors, fields, encs) ← try
    if !params.isEmpty then elabCommand (← `(variable $params*))
    let checked ← Internal.inspectRecursiveInductive T
    let .inductInfo info ← getConstInfo checked.typeName | throwUnsupportedSyntax
    if isPrivateName info.name || info.ctors.isEmpty || checked.recursiveFields.any (·.any id) then
      throwErrorAt T "derive_table_encoding: expected a public nonrecursive type with constructors"
    let encs ← runTermElabM fun _ => Term.withoutErrToSorry do
      let declared ← ps.mapM fun (p : Ident) => Term.elabTerm p none
      let check := Internal.checkParameters "derive_table_encoding" T declared
      check (← Term.elabTerm T none)
      for p in declared do check (← inferType p)
      checked.fieldTypes.mapM fun types => do
        let mut type := value
        for t in types.reverse do type ← `($t → $type)
        let domain ← Term.elabTerm type none
        Term.synthesizeSyntheticMVarsNoPostponing
        check (← instantiateMVars domain)
        let enc ← Internal.resolveEncoding domain
        check enc
        PrettyPrinter.delab enc
    pure (info.ctors.toArray, checked.fieldTypes, encs)
  finally
    elabCommand (← `(end))
  let f ← MonadQuotation.addMacroScope `f
  let f := mkIdent f
  let h := mkIdent (← MonadQuotation.addMacroScope `h)
  let mut tables : Array Term := #[]
  let mut proofs : Array (TSyntax `tactic) := #[]
  let mut eq : Term := h
  for ctor in ctors, types in fields, i in Array.range ctors.size do
    let xs ← (Array.range types.size).mapM fun j => do
      return mkIdent (← MonadQuotation.addMacroScope (Name.mkSimple s!"x{j}"))
    let mut table ← `($f ($(mkCIdent ctor) $xs:ident*))
    for x in xs.reverse do table ← `(fun $x => $table)
    tables := tables.push table
    let mut proof := eq
    if i + 1 < ctors.size then
      proof ← `((Prod.mk.inj $eq).1)
      eq ← `((Prod.mk.inj $eq).2)
    for _ in xs do proof ← `(congrFun $proof _)
    proofs := proofs.push (← `(tactic| exact $proof))
  let mut tuple := tables.back!
  let mut enc := encs.back!
  for t in tables.pop.reverse, e in encs.pop.reverse do
    tuple ← `(($t, $tuple))
    enc ← `(encProd $e $enc)
  elabCommand (← `($[$doc:docComment]? @[expose] public def $eT:ident $params* :
      ($T → $value) ↪ List Bool :=
    (⟨fun $f => $tuple, by
      intro f g $h:ident
      funext x
      cases x
      $proofs:tactic*⟩ : ($T → $value) ↪ _).trans $enc))
  elabCommand (← `(attribute [scoped encoding_rule] $eT:ident))

end Turing.MultiTapeTM
