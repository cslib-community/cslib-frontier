/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
public meta import CslibFrontier.Tactic.CertificatePreparation

/-!
# Synthesizing polynomial-time certificates

Adapted from the cslib `crypto` branch: named certificates are tried before their implementations
are unfolded. `fun_prop` handles composition; Aesop chooses loop rules and uses local growth
contracts. Certificates use fixed machines and independent polynomial resource
bounds across all encoded inputs. Plain search applies plain statements directly; it does not
lower a goal or restate its hypotheses tidily. Unknown algorithms still require certificates.
On ordinary failure, `polytime` includes one failed compositional attempt when the backend has
reported one. This is a search hint, not a claim that the subterm is uncomputable. Resource-limit
and interrupt exceptions are unchanged.

Plain search excludes rules that would start search in the internal tidy calculus. Whether an
imported rule is excluded is decided once per file and shared by later calls (#1155); rules of
the current module are classified by each call. Filtered `fun_prop` theorem and property tables
are cached once per invocation (recomputing only if declarations or `fun_prop` tables change
mid-tactic) and reused across constructor leaves, fast-path fallback, and Aesop nodes (#5976).
During search, primitive encodings (`⟨_, _⟩ : α ↪ List Bool`) and certified non-upstream program
definitions stay irreducible in the local environment copy so failed unifications never unfold
enumerations, encoding bodies, or already-certified programs; arithmetic and fallback `simp_all`
side-goal dischargers restore standard unfolding. On plain goals without top-level conditionals,
loops, or uncertified projections of conditionals or constructors, `polytime` first peels top-level
constructors (`++`, `::`, `Prod.mk`) and tries `fun_prop` directly (reusing its cache across
sibling leaves) before booting Aesop, falling back to Aesop without repeating an unchanged root
`fun_prop` call.

Goal preparation, shared with `ppt`, `logspace` and `space`, runs before the search.
`polytime [f, g]` unfolds the hinted definitions in the goal and inlines the `let`s they expose.
Every form replaces local encoding
`let`s (`let E := encProd encUnary encBits`) by their values in the goal and the hypotheses, and
adds the certificates stored in fields of local structures (a scheme's `S.decrypt_polyTime`, an
admissibility hypothesis's `h.guess`, a conjunction's components) as local facts.

## Main definitions

* `polytime`: prove a polynomial-time certificate using the `PolyTime` Aesop rule set.
* `Cslib.Tactic.prepareCertificateGoal`: the preparation shared by efficiency tactics.

## References

Adapted from Cslib/Tactic/PolyTime.lean on the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`; deterministic search consumes the canonical
plain calculus.
-/

public section

namespace Cslib.Tactic.PolyTime

open Turing.MultiTapeTM

@[aesop safe apply (rule_sets := [PolyTime])]
private theorem plainBoolNot {α : Type} {encIn : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) :
    ComputableInPolyTime (fun a => !(f a)) encIn encBool :=
  ComputableInPolyTime.bool_not.comp hf

-- Fix the pair-valued function before selecting its component encoding conversion.
attribute [aesop unsafe 80% apply (rule_sets := [PolyTime])]
  ComputableInPolyTime.fstWithEncoding ComputableInPolyTime.sndWithEncoding

attribute [aesop safe apply (rule_sets := [PolyTime])] ComputableInPolyTime.of_finite

-- A range fixes its element and list encodings before a joint fold certificate checks the
-- callback and the list interfaces. Keep this assignment as a backtrackable alternative.
attribute [aesop unsafe 95% apply (rule_sets := [PolyTime])] ComputableInPolyTime.range

-- Boolean scans hide the element encoding in their result. Resolve the list certificate before
-- searching for a joint callback certificate, including when the callback captures local values.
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

-- Binary combinators (`&&`, binary `*`, `decide (_ = _)`) are decomposed only by the low-priority
-- `polytimeCombinator` fallback below so `fun_prop` and named certificates stay primary and the
-- `@[fun_prop]` scopes of `PolyTime.Captured` and `PolyTime.Nat.Binary` are preserved.

-- Option eliminators, defaults, and maps hide the payload encoding in their result. Resolve the
-- option subterm first so Aesop can handle conditionals, loops, or nested eliminators inside their
-- branches.
attribute [program_certificate hvalue]
  ComputableInPolyTime.optionElimWithInput
  ComputableInPolyTime.optionGetDWithInput
  ComputableInPolyTime.optionMapWithInput

-- Expose inner table and loop obligations to Aesop when composition alone cannot finish them.
attribute [program_certificate hvalues] ComputableInPolyTime.pi_update'
attribute [program_certificate]
  ComputableInPolyTime.bitsReverseWithInput ComputableInPolyTime.listReverseWithInput

-- Joint computation resolves the list and accumulator encodings before the growth contract
-- uses them. Each conjunction retains the evidence that must agree on those choices.
attribute [program_certificate hcompute hbound]
  ComputableInPolyTime.foldlWithInput_of_bounded_growth
attribute [program_certificate hbound]
  ComputableInPolyTime.iterateWithInput_of_bounded_growth

open Lean Meta in
/-- Recover an unknown element encoding from a known canonical list representation before
synthesizing its interface. An arbitrary list representation must determine it independently. -/
private meta def synthListInterface (goal : MVarId) : MetaM Unit := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  unless target.isAppOf ``ListEncoding || target.isAppOf ``SizedListEncoding do
    throwError "expected a list interface"
  let element := target.getAppArgs[1]!
  let list ← whnfR target.getAppArgs[2]!
  if element.isMVar then
    if list.isAppOf ``encList then
      unless ← isDefEq element list.getAppArgs.back! do throwError "incompatible element encoding"
    else if list.isConstOf ``encBits then
      unless ← isDefEq element (mkConst ``encBool) do throwError "incompatible bit encoding"
  let target ← instantiateMVars target
  if target.hasExprMVar then throwError "encoding is not yet determined"
  goal.assign (← synthInstance target)

open Lean Meta Elab Tactic in
/-- Synthesize list interfaces after recovering the element encoding from a known representation. -/
@[aesop safe tactic (rule_sets := [PolyTime])
  (index := [target ListEncoding _ _, target SizedListEncoding _ _])]
private meta def polytimeListInstance : TacticM Unit := withMainContext do
  synthListInterface (← getMainGoal)
  replaceMainGoal []

-- Computed finite tables use the ordinary application rule. Its function-valued head cannot
-- be registered as a `fun_prop` theorem, so Aesop supplies this closure step.
attribute [aesop unsafe 75% apply (rule_sets := [PolyTime])]
  ComputableInPolyTime.pi_apply'

/-- Convert a unary natural certificate into a binary `encNat` certificate via `unary_to_binary`. -/
theorem Internal.plain_unary_to_binary {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime f encIn encNat :=
  ComputableInPolyTime.unary_to_binary.comp hf

open Lean Meta in
/-- Whether `encOut` is concretely the encoding constant `expected` (or a reducible constant alias
of it), without assigning encoding metavariables. -/
private meta def isConcreteEncoding (encOut : Expr) (expected : Name) : MetaM Bool := do
  let encOut := (← instantiateMVars encOut).consumeMData
  if encOut.isConstOf expected then
    return true
  if encOut.isConst && !encOut.isConstOf ``encNat && !encOut.isConstOf ``encUnary &&
      !encOut.isConstOf ``encBool && !encOut.isConstOf ``encBits then
    return (← whnfR encOut).isConstOf expected
  return false

open Lean in
/-- Reuse the shared efficiency-statement parser for plain `ComputableInPolyTime` goals. -/
private meta def parsePolyTimeStatement? (target : Expr) :
    Option Cslib.Tactic.EfficiencyStatement := do
  let stmt ← Cslib.Tactic.parseEfficiencyStatement? target
  guard (stmt.predicate == ``ComputableInPolyTime)
  return stmt

/-- Composition metadata for applying supplied local `ComputableInPolyTime` certificates. -/
private meta def polytimeCallSpec : Cslib.Tactic.KnownCallSpec := {
  predicate := ``ComputableInPolyTime
  compositionRule := ``ComputableInPolyTime.comp
  argumentBinder := `g
  certificateBinder := `hf
}

open Lean Meta in
/-- Inspect a program's input binder(s) and top-level body without traversing the whole term with
`Core.betaReduce` when the program is already a non-redex lambda. -/
private meta def withProgramInputAndBody {α : Type} (program : Expr)
    (k : Array Expr → Expr → MetaM α) : MetaM α := do
  match program.consumeMData with
  | .lam n d b bi =>
    withLocalDecl n bi d fun x => do
      let body := (b.instantiate1 x).consumeMData
      if body.isHeadBetaTarget then
        k #[x] (← Core.betaReduce body).consumeMData
      else
        k #[x] body
  | _ =>
    let program ← Core.betaReduce (← etaExpand program)
    lambdaTelescope program fun xs body => k xs body.consumeMData

open Lean Meta in
/-- Inspect a program's top-level body under its single input lambda. -/
private meta def withProgramBody {α : Type} (program : Expr) (k : Expr → MetaM α) : MetaM α :=
  withProgramInputAndBody program fun _ => k

open Lean Meta Elab Tactic in
/-- Low-priority fallback decomposing binary `*` and `decide (_ = _)` only after `fun_prop`
(`90%`), `PPT`/`fstWithEncoding` (`80%`), and `pi_apply'` (`75%`) cannot close the compound
expression directly, without altering global `@[fun_prop]` tables or intercepting unrelated
`decide` predicates. -/
@[aesop unsafe 70% tactic (rule_sets := [PolyTime])
  (index := [target ComputableInPolyTime _ _ _])]
private meta def polytimeCombinator : TacticM Unit := withMainContext <|
    Term.withoutErrToSorry <| withoutRecover do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let some stmt := parsePolyTimeStatement? target
    | throwError "expected a polynomial-time goal"
  let rule? ← withProgramBody stmt.program fun body => do
    if body.isAppOfArity ``HMul.hMul 6 then
      if ← isConcreteEncoding stmt.outputEncoding ``encNat then
        return some (``ComputableInPolyTime.binary_mul', false)
    else if body.isAppOfArity ``Decidable.decide 2 &&
        (body.getAppArgs[0]!).consumeMData.headBeta.isAppOfArity ``Eq 3 then
      return some (``ComputableInPolyTime.decide_eq', true)
    return none
  let some (rule, eagerLeft) := rule? | throwError "not a supported binary combinator"
  liftMetaTactic fun g => g.applyConst rule
  if eagerLeft then
    Cslib.Tactic.solveTagged `hleft
  if ← Aesop.hasSorry (mkMVar goal) then
    throwError "combinator decomposition admitted a premise"

open Lean Meta Elab Tactic in
/-- Fallback splitting a `&&` conjunction spine via `bool_and'` in one step, strictly below
`polytimeSimpFallback` (`10%`) so `let`/`!=` normalization and `fun_prop` run once at the root
before decomposing conjunctions that contain loops, conditionals, or `binary_mod'`. -/
@[aesop unsafe 9% tactic (rule_sets := [PolyTime])
  (index := [target ComputableInPolyTime _ _ _])]
private meta def polytimeBoolAnd : TacticM Unit := withMainContext <|
    Term.withoutErrToSorry <| withoutRecover do
  let isBoolAnd (g : MVarId) : MetaM Bool := g.withContext do
    let target := (← instantiateMVars (← g.getType)).consumeMData
    let some stmt := parsePolyTimeStatement? target | return false
    withProgramBody stmt.program fun body => pure (body.isAppOfArity ``Bool.and 2)
  let root ← getMainGoal
  unless ← isBoolAnd root do throwError "expected a Boolean conjunction"
  let mut queue : List MVarId := [root]
  let mut leaves : List MVarId := []
  while let g :: rest := queue do
    queue := rest
    if ← isBoolAnd g then
      let subgoals ← g.applyConst ``ComputableInPolyTime.bool_and'
      queue := subgoals ++ queue
    else
      leaves := g :: leaves
  replaceMainGoal leaves.reverse

open Lean Meta Elab Tactic in
/-- Fall back from concrete binary `encNat` output to `encUnary` through `unary_to_binary`, never
guessing `encNat` on an unassigned encoding metavariable. -/
@[aesop unsafe 30% tactic (rule_sets := [PolyTime])
  (index := [target ComputableInPolyTime _ _ _])]
private meta def polytimeUnaryToBinary : TacticM Unit := withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  let some stmt := parsePolyTimeStatement? target
    | throwError "expected a polynomial-time goal"
  unless ← isConcreteEncoding stmt.outputEncoding ``encNat do
    throwError "expected a binary natural output encoding"
  liftMetaTactic fun goal => goal.applyConst ``Internal.plain_unary_to_binary

open Lean Meta in
/-- Select the certificate family before searching, keeping plain goals in the plain calculus. -/
private meta def polytimePredicate (target : Expr) : MetaM Name := do
  let target := (← instantiateMVars target).consumeMData
  if target.isAppOf ``ComputableInPolyTime then return ``ComputableInPolyTime
  throwError "expected a polynomial-time goal"

open Lean Meta in
/-- Choose only the order of existing plain conditional recipes. Boolean guards retain their
arbitrary encoding and keep `ite_decide` as a fallback; non-Boolean concrete proposition guards
skip `ite` so unification never unfolds program bodies against `(_ = true)`. Inspection does not
retain metavariable assignments. -/
private meta def plainConditionalRules? (target : Expr) : MetaM (Option (Array Name)) := do
  let saved ← saveState
  try
    let target := (← instantiateMVars target).consumeMData
    let some stmt := parsePolyTimeStatement? target | return none
    withProgramBody stmt.program fun body => do
      let body ← if body.isAppOfArity ``ite 5 then pure body else whnfR body
      unless body.isAppOfArity ``ite 5 do return none
      let condition ← whnfR body.getAppArgs[1]!
      let boolean := condition.isAppOfArity ``Eq 3 &&
        condition.getAppArgs[0]!.isConstOf ``Bool &&
        condition.getAppArgs[2]!.isConstOf ``Bool.true
      if boolean then
        return some #[``ComputableInPolyTime.ite, ``ComputableInPolyTime.ite_decide]
      else if condition.hasExprMVar then
        return some #[``ComputableInPolyTime.ite_decide, ``ComputableInPolyTime.ite]
      else
        return some #[``ComputableInPolyTime.ite_decide]
  finally saved.restore

/-- Expose local routine certificates and their argument obligations as search alternatives. -/
-- Equal priority lets argument goals run before expensive alternatives at the parent goal.
@[aesop unsafe 100% tactic (rule_sets := [PolyTime])
  (index := [target ComputableInPolyTime _ _ _])]
private meta def polytimeKnownCall : Aesop.RuleTac :=
  Cslib.Tactic.applyKnownCall polytimeCallSpec

/-- Expose named deterministic certificates as search alternatives. -/
@[aesop unsafe 99% tactic (rule_sets := [PolyTime])
  (index := [target ComputableInPolyTime _ _ _])]
private meta def polytimeCertificate : Aesop.RuleTac := fun input => do
  let predicate ← input.goal.withContext do polytimePredicate (← input.goal.getType)
  Cslib.Tactic.applyCertificates predicate input

open Lean Meta in
/-- A supplied scan callback may constrain compatible encodings before the eager list proof.
The ordinary named-certificate rule retains the complete list-first alternative. -/
@[aesop unsafe 100% tactic (rule_sets := [PolyTime])
  (index := [target ComputableInPolyTime _ _ _])]
private meta def polytimeScanKnownCallback : Aesop.RuleTac := fun input => input.goal.withContext do
  let target := (← instantiateMVars (← input.goal.getType)).consumeMData
  unless target.isAppOf ``ComputableInPolyTime do throwError "expected a plain scan goal"
  let key ← Cslib.Tactic.efficiencyKey target
  unless key.program == ``List.any do throwError "expected a Boolean list scan"
  Cslib.Tactic.applyScanWithLocalCallback polytimeCallSpec
    ``ComputableInPolyTime.anyWithInput input

open Lean Meta Elab Tactic in
/-- Decompose constructors before generic composition can guess intermediate encodings. -/
private meta def polytimeConstruct (guard : TacticM Unit → TacticM Unit) : TacticM Unit :=
  withMainContext do
    let target := (← instantiateMVars (← getMainTarget)).consumeMData
    let some stmt := parsePolyTimeStatement? target
      | throwError "expected a polynomial-time goal"
    let rawBits := stmt.outputEncoding.isConstOf ``encBits
    let rule ← withProgramBody stmt.program fun body => do
      if body.isAppOf ``HAppend.hAppend || body.isAppOf ``List.append then
        return if rawBits then ``ComputableInPolyTime.bitsAppend
          else ``ComputableInPolyTime.listAppend'
      if body.isAppOf ``List.cons then
        return if rawBits then ``ComputableInPolyTime.bitsCons
          else ``ComputableInPolyTime.cons'
      if body.isAppOf ``Prod.mk then return ``ComputableInPolyTime.prod
      throwError "expected a constructor"
    guard <| liftMetaTactic fun goal => do
      goal.applyConst rule

open Lean in
/-- Whether a constant name is in the raw family: its component after `Turing.MultiTapeTM` starts
with `ComputableTidily` or `ComputesTidily`. -/
private meta def isRawFamilyName : Name → Bool
  | .str (.str (.str (.str .anonymous "Turing") "MultiTapeTM") "Internal") head =>
    head.startsWith "ComputableTidily" || head.startsWith "ComputesTidily"
  | .str (.str (.str .anonymous "Turing") "MultiTapeTM") head =>
    head.startsWith "ComputableTidily" || head.startsWith "ComputesTidily"
  | .str parent _ | .num parent _ => isRawFamilyName parent
  | .anonymous => false

open Lean in
/-- Whether a module name belongs to an upstream library root that never declares
`Turing.MultiTapeTM` raw-family constants, allowing `rawImportClosure` to skip scanning its
exported symbol list and `certifiedProgramConstants` to leave upstream definitions unfoldable. -/
private meta def isUpstreamModule : Name → Bool
  | .str .anonymous s =>
    s == "Init" || s == "Std" || s == "Lean" || s == "Mathlib" || s == "Batteries" ||
      s == "Aesop" || s == "Qq" || s == "ProofWidgets" || s == "ImportGraph" ||
      s == "Plausible" || s == "LeanSearchClient" || s == "Cli"
  | .str parent _ | .num parent _ => isUpstreamModule parent
  | .anonymous => false

open Lean in
/-- For each imported module, whether its import closure declares a raw-family constant. -/
private meta def rawImportClosure (header : EnvironmentHeader) : Std.HashMap Name Bool := Id.run do
  -- Imports are dependency-first. A theorem in a module with no raw-family declaration in
  -- its import closure cannot hide one behind an alias: aliases cannot refer to later modules.
  let mut rawModules : Std.HashMap Name Bool := {}
  for i in [:header.moduleNames.size] do
    let moduleName := header.moduleNames[i]!
    let data := header.moduleData[i]!
    let importsRaw := data.imports.any fun imported => rawModules.getD imported.module true
    let isRaw := importsRaw ||
      (!isUpstreamModule moduleName && data.constNames.any isRawFamilyName)
    rawModules := rawModules.insert moduleName isRaw
  return rawModules

open Lean in
/-- `rawImportClosure` of the imports, which are fixed for the whole file. Importing only creates
the thunk: the first tactic invocation scans the imported constants, and every later one,
including proofs elaborated in parallel, reuses the result. The extension stores no entries. -/
private meta initialize rawImportClosureExt :
    PersistentEnvExtension Empty Empty (Thunk (Std.HashMap Name Bool)) ←
  registerPersistentEnvExtension {
    mkInitial := pure (.pure {})
    addImportedFn := fun _ => do
      let header := (← read).env.header
      return .mk fun _ => rawImportClosure header
    addEntryFn := fun rawModules _ => rawModules
    exportEntriesFn := fun _ => #[] }

open Lean Meta in
/-- Whether `type` contains any unassigned metavariable, local `let` variable, or reducible
constant from the current module or a raw-importing module that `whnfR` could unfold to a
raw-family predicate. -/
private meta def mayHideRawAlias (type : Expr) : MetaM Bool := do
  let lctx ← getLCtx
  if (type.find? fun e => match e with
      | .mvar _ => true
      | .fvar fid => match lctx.find? fid with
        | some decl => decl.isLet
        | none => false
      | _ => false).isSome then
    return true
  let env ← getEnv
  let rawModules := (rawImportClosureExt.getState env).get
  let candidates := type.foldConsts ({} : Std.HashSet Name) fun n acc =>
    let mayUseRaw := match env.getModuleIdxFor? n with
      | some i => rawModules.getD env.header.moduleNames[i.toNat]! true
      | none => true
    if mayUseRaw then acc.insert n else acc
  for n in candidates do
    if ← isReducible n then return true
  return false

open Lean Meta in
/-- Inspect proposition aliases with the same reducible transparency used by `fun_prop`.
`Meta.transform` maintains binder context, including dependent and quantified premises; data and
proof implementations are not unfolded merely to classify a transition's proposition. -/
private meta def rawTransitionPremise (type : Expr) : MetaM Bool := do
  if (type.find? fun e => match e with
      | .const n _ => isRawFamilyName n
      | _ => false).isSome then
    return true
  unless ← mayHideRawAlias type do return false
  let inspect : StateRefT Bool MetaM Unit := do
    discard <| Meta.transform type (pre := fun e => do
      if ← get then return .done e
      let reduced ← if ← isProp e then whnfR e else pure e
      if let .const name _ := reduced.getAppFn then
        if isRawFamilyName name then
          set true
          return .done reduced
      return .continue (some reduced))
  return (← inspect.run false).2

open Lean in
/-- Classifications of imported declarations, shared by every invocation in a file. -/
private meta structure ImportedRuleCache where
  premises : Std.HashMap Name Bool := {}
  properties : Std.HashMap Name Bool := {}

open Lean Mathlib.Meta.FunProp in
/-- Snapshot of environment declaration and `fun_prop` extension metadata used to detect
mid-tactic changes that invalidate cached filtered `fun_prop` tables. `funPropDeclsExt` entry
counts are omitted because `Mathlib.Meta.FunProp.addFunPropDecl` always uses global `addEntry`
(bumping `declsNewEntries`) and `DiscrTree`'s `PersistentHashMap` has no `O(1)` size. -/
private meta structure PlainFunPropKey where
  isExporting : Bool
  constGen : Nat
  morNewEntries : Nat
  morStackDepth : Nat
  morActiveScopes : Nat
  morTriesSize : Nat
  morEntryCount : Nat
  declsNewEntries : Nat
  declsStackDepth : Nat
  declsActiveScopes : Nat
  deriving BEq

open Lean Mathlib.Meta.FunProp in
/-- Per-invocation cached filtered `fun_prop` tables for plain search. -/
private meta structure CachedPlainFunProp where
  key : PlainFunPropKey
  morTheorems : GeneralTheorems
  /-- Filtered `funPropDeclsExt` state when at least one raw property was removed; `none` when
  the active `funPropDeclsExt` state already contains no raw properties. -/
  funPropDecls? : Option FunPropDecls

open Lean in
private meta structure PlainRuleCache where
  /-- The file's shared classifications of imported declarations, when this invocation may use
  them; see `importedRuleCacheExt`. -/
  shared : Option (IO.Ref ImportedRuleCache) := none
  /-- Lazy per-invocation classifications for current-module declarations (and imported rules
  when `shared` is `none`). -/
  localRules : Option (IO.Ref ImportedRuleCache) := none
  /-- Per-invocation cache of filtered `fun_prop` tables, populated lazily on first
  `funPropWithPlainBoundary` call and reused across constructor leaves and Aesop search nodes. -/
  funPropTables : Option (IO.Ref (Option CachedPlainFunProp)) := none
  /-- Per-invocation memo of `hasKnownCall` answers for mvar-free `(goal, target, candidateTypes)`
  so complementary safe and unsafe decomposition rules do not repeat the same local-call probe. -/
  localCalls : Option (IO.Ref (Std.HashMap (MVarId × Expr × Array Expr) Bool)) := none
  /-- Whether `certifiedProgramConstants` should fold certified non-upstream program definitions
  during this attempt (disabled on `evalPolytime`'s completeness retry). -/
  guardCertifiedPrograms : Bool := true
  /-- Set to `true` whenever `certifiedProgramConstants` folds at least one program definition,
  so `evalPolytime` retries without program folding only when the guard actually took effect. -/
  blockedAnyProgram : Option (IO.Ref Bool) := none

/-- Empty per-invocation classification state. -/
private meta instance : Inhabited PlainRuleCache := ⟨{}⟩

open Lean in
private meta initialize rawPremiseCache : EnvExtension (Option PlainRuleCache) ←
  registerEnvExtension (pure none) (asyncMode := .local)

open Lean Meta in
/-- Test whether any local routine certificate applies to the current goal, reusing the
per-invocation `PlainRuleCache.localCalls` memo when the goal and matching local certificates
contain no unassigned metavariables. -/
private meta def hasLocalCall (goal : MVarId) : MetaM Bool := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let mut candidateTypes : Array Expr := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let declType := decl.type.consumeMData
    if declType.isAppOf ``ComputableInPolyTime then
      candidateTypes := candidateTypes.push (← instantiateMVars declType)
  if candidateTypes.isEmpty then return false
  let env ← getEnv
  if !target.hasExprMVar && candidateTypes.all (!·.hasExprMVar) then
    if let some cacheRef := (rawPremiseCache.getState env).bind (·.localCalls) then
      let key := (goal, target, candidateTypes)
      if let some cached := (← cacheRef.get).get? key then
        return cached
      let result ← Cslib.Tactic.hasKnownCall polytimeCallSpec goal
      cacheRef.modify (·.insert key result)
      return result
  Cslib.Tactic.hasKnownCall polytimeCallSpec goal

open Lean Meta Elab Tactic in
/-- Commit to decomposition only when no local certificate supplies an alternative. The matcher
restores the caller's state and leaves argument preparation open, so this tests applicability
without choosing an intermediate encoding. -/
private meta def withoutLocalCall (tactic : TacticM Unit) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  discard <| polytimePredicate (← goal.getType)
  if ← hasLocalCall goal then throwError "a local certificate is an alternative to decomposition"
  tactic

open Lean Meta Elab Tactic in
/-- Retain decomposition as an alternative when a local certificate competes with it. -/
private meta def withLocalCall (tactic : TacticM Unit) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  discard <| polytimePredicate (← goal.getType)
  unless ← hasLocalCall goal do throwError "no competing local certificate"
  tactic

open Lean in
/-- Classifications of imported declarations, filled on first use and shared by every later
invocation in the file, including proofs elaborated in parallel. Each entry is a function of the
declaration's type and of imported constants' definitions and reducibility, which are fixed for
the file except for the reducibility changes checked by `importedClassificationsStable`. Parallel
proofs may classify the same declaration concurrently; they compute and insert the same value, so
the race is benign and the cache contents are deterministic. The extension stores no entries. -/
private meta initialize importedRuleCacheExt :
    PersistentEnvExtension Empty Empty (Option (IO.Ref ImportedRuleCache)) ←
  registerPersistentEnvExtension {
    mkInitial := pure none
    addImportedFn := fun _ => some <$> IO.mkRef {}
    addEntryFn := fun cache _ => cache
    exportEntriesFn := fun _ => #[] }

open Lean Meta in
/-- Whether the current module's reducibility changes leave every classification of an imported
declaration unchanged. Classification unfolds only `@[reducible]` constants, and otherwise only
looks for a universe in the type of a term, which unfolding a `Prop`-valued constant never
produces. A module cannot change the reducible status of an imported constant without
`allowUnsafeReducibility`; a change to that status, or to a constant that is not `Prop`-valued,
makes the invocation classify imported declarations itself. -/
private meta def importedClassificationsStable : MetaM Bool := do
  let env ← getEnv
  let state := reducibilityExtraExt.getState env
  state.map₂.foldlM (init := true) fun stable name status => do
    unless stable do return false
    -- A current-module constant cannot occur in an imported declaration.
    let some i := env.getModuleIdxFor? name | return true
    let imported := state.map₁.get? name |>.getD <|
      match (reducibilityCoreExt.getModuleEntries env i).binSearch (name, .semireducible)
          (fun a b => Name.quickLt a.1 b.1) with
      | some (_, status) => status
      | none => .semireducible
    if status == .reducible || imported == .reducible then return false
    let some info := env.find? name | return false
    forallTelescopeReducing info.type fun _ body => return body.isProp

open Lean Meta in
/-- Classify a declaration, reusing the invocation's `localRules` cache and, for an imported
declaration, the file's shared classifications. A declaration from a module whose import closure
declares no raw-family constant needs no inspection. -/
private meta def classifyRule (name : Name)
    (lookup : ImportedRuleCache → Std.HashMap Name Bool)
    (record : ImportedRuleCache → Bool → ImportedRuleCache) (classify : MetaM Bool) :
    MetaM Bool := do
  let env ← getEnv
  let some state := rawPremiseCache.getState env | classify
  let modIdx? := env.getModuleIdxFor? name
  let cache? := match state.shared, modIdx? with
    | some cache, some _ => some cache
    | _, _ => state.localRules
  let some cache := cache? | classify
  if let some result := (lookup (← cache.get)).get? name then return result
  let mayUseRaw := match modIdx? with
    | some i => (rawImportClosureExt.getState env).get.getD env.header.moduleNames[i.toNat]! true
    | none => true
  let result ← if mayUseRaw then classify else pure false
  cache.modify (record · result)
  return result

open Lean Meta in
/-- Inspect premises under their data parameters; a complete certificate has no raw premise. -/
private meta def typeHasRawPremise (type : Expr) : MetaM Bool :=
  forallTelescope type fun xs _ =>
    xs.anyM fun x => do
      let premise ← inferType x
      if ← isProp premise then rawTransitionPremise premise else pure false

open Lean Meta in
/-- Inspect a registered rule's hypotheses, including reducible proposition aliases. -/
private meta def hasRawPremise (name : Name) : MetaM Bool := do
  let some info := (← getEnv).find? name | return true
  classifyRule name (·.premises)
    (fun cache result => { cache with premises := cache.premises.insert name result })
    (typeHasRawPremise info.type)

open Lean Meta in
/-- Recognize raw properties themselves, including full-arity reducible aliases. -/
private meta def isRawProperty (name : Name) : MetaM Bool := do
  let some info := (← getEnv).find? name | return true
  classifyRule name (·.properties)
    (fun cache result => { cache with properties := cache.properties.insert name result })
    (forallTelescope info.type fun xs _ => do
      rawTransitionPremise (mkAppN (← mkConstWithLevelParams name) xs))

open Lean Meta Mathlib.Meta.FunProp in
/-- Remove raw function properties from `decls`, returning `none` when no property is raw so
callers can skip modifying `funPropDeclsExt`. Ordinary theorem descriptors remain: raw premises can
use complete local evidence through the discharger, while missing property metadata prevents
recursive raw function-property proof search. -/
private meta def plainFunPropDecls? (decls : FunPropDecls) : MetaM (Option FunPropDecls) := do
  let rawProperties ← decls.decls.foldValuesM
    (init := ({} : Std.HashSet Name)) fun names decl => do
      return if ← isRawProperty decl.funPropName then names.insert decl.funPropName else names
  if rawProperties.isEmpty then return none
  -- Local implications are enumerated independently of the theorem tables. Their raw premises
  -- may use supplied assumptions, but cannot initiate raw function-property proof search.
  return some { decls with decls := decls.decls.fold (init := {}) fun tree _ decl =>
    if rawProperties.contains decl.funPropName then tree
    else tree.insertKeyValue decl.path decl }

open Lean Meta Mathlib.Meta.FunProp in
/-- Retain ordinary general rules while excluding raw construction premises.
Both evaluated entries and lazy entries must be removed from this per-search tree. -/
private meta def plainGeneralTheorems (thms : GeneralTheorems) : MetaM GeneralTheorems := do
  let mut seen : Std.HashSet Name := {}
  let mut blocked : Std.HashSet Name := {}
  for node in thms.theorems.tries do
    for rule in node.values do
      if !seen.contains rule.thmName then
        seen := seen.insert rule.thmName
        if ← hasRawPremise rule.thmName then blocked := blocked.insert rule.thmName
    for (_, rule) in node.pending do
      if !seen.contains rule.thmName then
        seen := seen.insert rule.thmName
        if ← hasRawPremise rule.thmName then blocked := blocked.insert rule.thmName
  if blocked.isEmpty then return thms
  return { thms with theorems := { thms.theorems with
    tries := thms.theorems.tries.map fun node =>
      { node with
        values := node.values.filter fun rule => !blocked.contains rule.thmName
        pending := node.pending.filter fun entry => !blocked.contains entry.2.thmName } } }

open Lean Mathlib.Meta.FunProp in
/-- Capture declaration and `fun_prop` extension metadata for `PlainRuleCache.funPropTables`. -/
private meta def plainFunPropKey (env : Environment) : PlainFunPropKey :=
  let morExt := morTheoremsExt.ext.getState env
  let (mor, morActiveScopes) := match morExt.stateStack with
    | top :: _ => (top.state, top.activeScopes.size)
    | [] => ({}, 0)
  let morEntryCount := mor.theorems.tries.foldl (init := 0) fun acc node =>
    acc + node.values.size + node.pending.size
  let declsExt := funPropDeclsExt.ext.getState env
  let declsActiveScopes := match declsExt.stateStack with
    | top :: _ => top.activeScopes.size
    | [] => 0
  { isExporting := env.isExporting
    constGen := env.constGen
    morNewEntries := morExt.newEntries.length
    morStackDepth := morExt.stateStack.length
    morActiveScopes
    morTriesSize := mor.theorems.tries.size
    morEntryCount
    declsNewEntries := declsExt.newEntries.length
    declsStackDepth := declsExt.stateStack.length
    declsActiveScopes }

open Lean Meta Mathlib.Meta.FunProp in
/-- Return filtered `morTheorems` and optional filtered `funPropDecls` for `env`, reusing the
per-invocation cache inside `PlainRuleCache` while declarations and `fun_prop` tables are
unchanged. -/
private meta def getPlainFunPropTables : MetaM (GeneralTheorems × Option FunPropDecls) := do
  let env ← getEnv
  let some cacheRef := (rawPremiseCache.getState env).bind (·.funPropTables) |
    return (← plainGeneralTheorems (morTheoremsExt.getState env),
      ← plainFunPropDecls? (funPropDeclsExt.getState env))
  let key := plainFunPropKey env
  if let some cached ← cacheRef.get then
    if cached.key == key then
      return (cached.morTheorems, cached.funPropDecls?)
  let morTheorems ← plainGeneralTheorems (morTheoremsExt.getState env)
  let funPropDecls? ← plainFunPropDecls? (funPropDeclsExt.getState env)
  cacheRef.set (some { key, morTheorems, funPropDecls? })
  return (morTheorems, funPropDecls?)

open Lean Meta in
/-- Whether `name` cannot reduce further under `whnfR` (neither reducible nor a matcher, recursor,
or projection function). -/
private meta def isRigidHead (env : Environment) (name : Name) : MetaM Bool := do
  return !(← isReducible name) && !isMatcherCore env name && !isRecCore env name &&
    !env.isProjectionFn name

open Lean Meta in
/-- Build a pre-filter for local hypotheses that could match `target`. Always skips non-`Prop`
declarations when `target` is a `Prop`; when `reducibleOnly` is true, also skips declarations
whose non-reducible rigid conclusion head differs from `target`'s non-reducible rigid head
constant. -/
private meta def mkLocalHypFilter (target : Expr) (reducibleOnly : Bool) :
    MetaM (LocalDecl → MetaM Bool) := do
  let env ← getEnv
  let targetIsProp ← isProp target
  let targetHead? ←
    if reducibleOnly then
      match target.getAppFn.constName? with
      | some h => if ← isRigidHead env h then pure (some h) else pure none
      | none => pure none
    else
      pure none
  return fun decl => do
    if decl.isImplementationDetail then return false
    if targetIsProp then
      unless ← isProp decl.type do return false
    if let some targetHead := targetHead? then
      if let some declHead := Cslib.Tactic.conclusionHeadName? decl.type then
        if declHead != targetHead && (← isRigidHead env declHead) then return false
    return true

open Lean Meta in
/-- Retain Aesop's local application alternatives and priority, excluding only rules which would
start raw search from a plain goal. Adapted from `Aesop.BuiltinRules.applyHyps` (Jannis Limperg). -/
meta def Internal.applyLocalCertificates : Aesop.RuleTac := fun input => input.goal.withContext do
  let target := (← instantiateMVars (← input.goal.getType)).consumeMData
  let mayMatch ← mkLocalHypFilter target (input.options.applyHypsTransparency == .reducible)
  let mut applications := #[]
  for decl in ← getLCtx do
    unless ← mayMatch decl do continue
    let saved ← saveState
    let app? ← try
      let app ← Aesop.BuiltinRules.applyHyp decl.fvarId input.goal
        input.options.applyHypsTransparency
      pure (some app)
    catch _ => pure none
    finally saved.restore
    if let some app := app? then
      unless ← typeHasRawPremise decl.type do
        applications := applications.push app
  return ⟨applications⟩

open Lean Meta in
/-- Project only the builtin local-application descriptor. Nested eager searches read this same
scoped rule set; all rule identity, indexing, priority, simp and simproc data are retained. -/
private meta def plainBuiltinEnvironment (env : Environment) : MetaM Environment := do
  let (ext, _, _, _, _) ← Aesop.Frontend.getGlobalRuleSetData `builtin
  let state := ext.getState env
  let initial := (({} : Aesop.Index Aesop.UnsafeRuleInfo), ({} : Std.HashSet Aesop.RuleName))
  let (index, matched) := state.unsafeRules.fold (init := initial) fun (index, matched) rule =>
    let isTarget := rule.name.name == ``Aesop.BuiltinRules.applyHyps
    let matched := if isTarget then matched.insert rule.name else matched
    let rule := if isTarget then
      { rule with tac := .ruleTac ``Internal.applyLocalCertificates } else rule
    (index.add rule rule.indexingMode, matched)
  unless matched.size == 1 do throwError "expected one builtin local-application rule"
  return Cslib.Tactic.modifyLocalScopedState ext env fun state =>
    { state with unsafeRules := index }

open Lean Meta Mathlib.Meta.FunProp in
/-- Prepare only immutable global declaration classifications, never proofs or local evidence.
Imported declarations are classified on demand through the file's shared cache when the
current module's reducibility changes permit it; current-module rules (and imported rules when
reducibility changed) are classified lazily per invocation. -/
private meta def preparePlainRuleMemo : MetaM PlainRuleCache := do
  let env ← getEnv
  let shared ← if ← importedClassificationsStable then
      pure (importedRuleCacheExt.getState env) else pure none
  let localRules ← IO.mkRef ({} : ImportedRuleCache)
  let funPropTables ← IO.mkRef (none : Option CachedPlainFunProp)
  let localCalls ← IO.mkRef ({} : Std.HashMap (MVarId × Expr × Array Expr) Bool)
  return {
    shared
    localRules := some localRules
    funPropTables := some funPropTables
    localCalls := some localCalls
  }

open Lean Meta Elab Tactic in
/-- Reuse global classification answers across one invocation, and those of imported declarations
across the file. Rule tables, certificate lookup, matching and local evidence are not projected
or cached by this wrapper. -/
meta def Internal.withPlainRuleMemo (action : TacticM Unit) : TacticM Unit := do
  let env ← getEnv
  if (rawPremiseCache.getState env).isSome then
    action
  else
    let memo ← preparePlainRuleMemo
    withEnv (rawPremiseCache.setState env (some memo)) action

open Lean Meta Elab Tactic in
/-- Apply the deterministic boundary using the current tables and scoped classification memo.
Named-certificate metadata retain their priorities and eager obligations. -/
meta def Internal.withPlainRuleCache (action : TacticM Unit) : TacticM Unit :=
  Internal.withPlainRuleMemo do
    let env ← getEnv
    let certState := Cslib.Tactic.certificateExt.getState env
    let mut anyBlocked := false
    for (_, entries) in certState do
      for (name, _) in entries do
        if ← hasRawPremise name then
          anyBlocked := true
          break
      if anyBlocked then break
    let env ← if anyBlocked then do
      let certificates ← certState.foldM (init := {}) fun certificates key entries => do
        let entries ← entries.filterM fun (name, _) => return !(← hasRawPremise name)
        return certificates.insert key entries
      pure (Cslib.Tactic.modifyLocalScopedState Cslib.Tactic.certificateExt env fun _ =>
        certificates)
    else
      pure env
    let env ← plainBuiltinEnvironment env
    withEnv env action

open Lean Meta in
/-- Instantiate a supplied local certificate family without proving any new premise, using
reducible transparency only so non-matching hypotheses never unfold program definitions. Every
argument must be determined by the requested type; implications with missing evidence fail. -/
private meta def knownLocalCertificate (target : Expr) : MetaM (Option Expr) := do
  let target := (← instantiateMVars target).consumeMData
  let mayMatch ← mkLocalHypFilter target true
  for decl in ← getLCtx do
    unless ← mayMatch decl do continue
    let saved ← saveState
    let proof? ← withReducible <| Cslib.Tactic.matchLocalCertificate decl.toExpr target
    if proof?.isSome then return proof?
    saved.restore
  return none

open Lean Meta in
/-- Keep conditional guards and branches in joint search. Complete supplied guard evidence may
fix an encoding without an unsafe child-step penalty. The unprepared application is retained,
so that evidence and encoding alternatives remain available if later premises fail. -/
@[aesop unsafe 98% tactic (rule_sets := [PolyTime])
  (index := [target ComputableInPolyTime _ _ _])]
private meta def polytimeConditional : Aesop.RuleTac := fun input => input.goal.withContext do
  let some rules ← plainConditionalRules? (← input.goal.getType)
    | throwError "expected a plain conditional program"
  let capture (goals : List MVarId) (probability : Float) : Aesop.BaseM Aesop.RuleApplication := do
    let goals ← goals.toArray.mapM (Aesop.mvarIdToSubgoal input.goal)
    return {
      goals
      postState := ← saveState
      scriptSteps? := none
      successProbability? := some ⟨probability⟩ }
  let initial ← saveState
  let mut applications := #[]
  for i in [:rules.size] do
    try
      let goals ← withReducible <| input.goal.applyConst rules[i]!
      let applied ← saveState
      let probability := if i == 0 then 0.98 else 0.97
      try
        let name := if rules[i]! == ``ComputableInPolyTime.ite then `hc else `hcondition
        if let some guard ← goals.findM? fun goal => return name.isSuffixOf (← goal.getTag) then
          let proof? ← guard.withContext do knownLocalCertificate (← guard.getType)
          if let some proof := proof? then
            guard.assign proof
            let remaining ← goals.filterM fun goal => return !(← goal.isAssignedOrDelayedAssigned)
            applications := applications.push (← capture remaining probability)
      catch _ => pure ()
      finally applied.restore
      applications := applications.push (← capture goals probability)
    catch _ => pure ()
    finally initial.restore
  if applications.isEmpty then throwError "no conditional recipe applies"
  return ⟨applications⟩

open Lean Meta Elab Tactic in
/-- Finish a supplied-guard conditional before a generic unsafe rule can close its parent.
Only supplied local evidence and conditional recipes run in this optional attempt; complete
proofs alone commit. Unresolved targets and competing local/named calls retain the
ordinary joint alternatives, including every unprepared application. -/
@[aesop safe -21 tactic (rule_sets := [PolyTime])
  (index := [target ComputableInPolyTime _ _ _])]
private meta def polytimeConditionalFast : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  if target.hasExprMVar then throwError "conditional target is not yet determined"
  let some rules ← plainConditionalRules? target
    | throwError "expected a plain conditional program"
  if ← hasLocalCall goal then throwError "a local certificate precedes conditional decomposition"
  let key ← Cslib.Tactic.efficiencyKey target
  unless ((Cslib.Tactic.certificateExt.getState (← getEnv)).getD key #[]).isEmpty do
    throwError "a named certificate precedes conditional decomposition"
  for rule in rules do
    let before ← saveState
    try
      let goals ← withReducible <| goal.applyConst rule
      let guardName := if rule == ``ComputableInPolyTime.ite then `hc else `hcondition
      let some guard ← goals.findM? fun g => return guardName.isSuffixOf (← g.getTag)
        | throwError "conditional rule produced no guard premise"
      let some proof ← guard.withContext do knownLocalCertificate (← guard.getType)
        | throwError "conditional guard needs joint search"
      guard.assign proof
      let remaining ← goals.filterM fun g => return !(← g.isAssignedOrDelayedAssigned)
      setGoals remaining
      unless remaining.isEmpty do
        let known := mkIdent ``Internal.applyLocalCertificates
        -- Reuse the registered descriptor: resolving its private declaration by syntax
        -- would depend on whether the caller is elaborating an exported theorem.
        let env ← getEnv
        let (ext, _, _, _, _) ← Aesop.Frontend.getGlobalRuleSetData `PolyTime
        let index := (ext.getState env).unsafeRules.fold (init := {}) fun index rule =>
          if rule.name.name == ``polytimeConditional then index.add rule rule.indexingMode
          else index
        let env := Cslib.Tactic.modifyLocalScopedState ext env fun _ =>
          { Aesop.BaseRuleSet.empty with unsafeRules := index }
        withEnv env do
          evalTactic (← `(tactic| solve | all_goals
            aesop
              (config :=
                { terminal := true
                  enableSimp := false
                  assumptionTransparency := .reducible
                  applyHypsTransparency := .reducible })
              (rule_sets := [-builtin, -default, PolyTime])
              (add unsafe 100% tactic $known:ident)))
      if ← Aesop.hasSorry (mkMVar goal) then throwError "conditional premise was admitted"
      return
    catch _ => before.restore
  throwError "no supplied-guard conditional proof closed all premises"

open Lean in
/-- The current invocation's rendered hint. The reference survives search backtracking, but the
local environment containing it is discarded when the invocation finishes. -/
private meta initialize failureHint : EnvExtension (Option (IO.Ref (Option String))) ←
  registerEnvExtension (pure none) (asyncMode := .local)

open Lean Elab Tactic in
/-- Collect one backend hint without rerunning search, reporting it as a failure of the tactic
`tacticName`. Each invocation, including a nested one, has its own reference; `withEnv` restores
the caller's environment even on resource exceptions. The ordinary `catch` does not intercept
Lean's resource-limit or interrupt exceptions. -/
meta def Internal.withFailureHint (tacticName : String) (action : TacticM Unit) :
    TacticM Unit := do
  let hint ← IO.mkRef (none : Option String)
  try
    withEnv (failureHint.setState (← getEnv) (some hint)) action
  catch ex =>
    let some message ← hint.get | throw ex
    match ex with
    | .error ref messageData =>
      throw <| .error ref (messageData ++ .note m!"{tacticName} could not certify a subterm in \
        one attempted route:\n{message}")
    | .internal .. => throw ex

open Lean in
/-- Whether `type`, under universal binders and metadata, returns `Prop` or an encoding
`α ↪ List Bool`. -/
private meta partial def isEncodingOrPropType (type : Expr) : Bool :=
  match type.consumeMData with
  | .forallE _ _ b _ => isEncodingOrPropType b
  | e => e.isProp || Cslib.Tactic.returnsEncoding e

open Lean Meta Mathlib.Meta.FunProp in
/-- Collect non-upstream semireducible program definitions referenced in `target` that already
have a `ComputableInPolyTime` certificate (either registered with `fun_prop` or supplied as a local
hypothesis head), excluding encoding aliases (`_ ↪ List Bool`) and `Prop`-valued definitions.
Keeping these folded via `withEncodingGuard` prevents failed `fun_prop` candidate unifications
from unfolding large certified program bodies while keeping `Function.comp`, `Nat.succ`,
`Decidable.decide`, and encoding aliases unfoldable. Checking `getReducibilityStatus ==
.semireducible` also skips constants already folded by an outer guard so nested calls preserve
`Environment.synthCache`. -/
private meta def certifiedProgramConstants (target : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  if let some state := rawPremiseCache.getState env then
    if !state.guardCertifiedPrograms then return #[]
  let fnThms := (functionTheoremsExt.getState env).theorems
  let mut localHeads : Std.HashSet Name := {}
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    if let some stmt := parsePolyTimeStatement? (← instantiateMVars decl.type) then
      if let some h ← withProgramBody stmt.program fun body => pure body.getAppFn.constName? then
        localHeads := localHeads.insert h
  let candidates := target.foldConsts ({} : Std.HashSet Name) fun n acc =>
    match env.getModuleIdxFor? n with
    | some idx =>
      if isUpstreamModule env.header.moduleNames[idx.toNat]! then acc else acc.insert n
    | none => acc.insert n
  let mut blocked : Array Name := #[]
  for n in candidates do
    if n == ``ComputableInPolyTime then continue
    let hasCert := localHeads.contains n ||
      !((fnThms.getD n {}).getD ``ComputableInPolyTime #[]).isEmpty
    if !hasCert then continue
    let some (.defnInfo info) := env.find? n | continue
    if isEncodingOrPropType info.type then continue
    if (← getReducibilityStatus n) != .semireducible then continue
    blocked := blocked.push n
  if !blocked.isEmpty then
    if let some flag := (rawPremiseCache.getState env).bind (·.blockedAnyProgram) then
      flag.set true
  return blocked

open Lean Meta Elab Tactic Mathlib.Meta.FunProp in
/-- Core compositional backend with optional `fun_prop` cache reuse across sibling goals sharing
the same local context. Keeps certified non-upstream program definitions folded via
`withEncodingGuard` so failed theorem unifications do not unfold large program bodies, and
discharges local assumptions and `optParam` directly in `MetaM`. -/
private meta def funPropWithPlainBoundaryCore (maxSteps : Nat)
    (cache : Simp.Cache := {}) : TacticM Simp.Cache := do
  withMainContext do
    let goal ← getMainGoal
    let target ← instantiateMVars (← goal.getType)
    let blocked ← certifiedProgramConstants target
    Cslib.Tactic.withEncodingGuard (extraBlocked := blocked) do
      let disch : Expr → MetaM (Option Expr) := fun e => do
        if let some fvarId ← withReducible <| findLocalDeclWithType? e then
          return some (mkFVar fvarId)
        let mayMatch ← mkLocalHypFilter e false
        if let some decl ← (← getLCtx).findDeclRevM? fun decl => do
            if ← mayMatch decl then
              let saved ← saveState
              if ← isDefEq decl.type e then
                return some decl
              saved.restore
            return none then
          return some decl.toExpr
        if let some val := e.getOptParamDefault? then
          return some val
        if e.isAutoParam then
          let dischTac ← `(tactic| infer_param)
          if let some proof ← tacticToDischarge dischTac e then return some proof
        if ← rawTransitionPremise e then knownLocalCertificate e else pure none
      let ctx : Mathlib.Meta.FunProp.Context := { config := { maxSteps }, disch }
      let env ← getEnv
      let (morTheorems, funPropDecls?) ← getPlainFunPropTables
      let state : Mathlib.Meta.FunProp.State := {
        cache
        morTheorems
        -- Raw predicates are absent from the scoped property table below. Keeping transition
        -- descriptors therefore permits supplied raw evidence through `disch`, without starting
        -- raw function-property search to manufacture that evidence.
        transitionTheorems := transitionTheoremsExt.getState env }
      let runFunProp := (funProp target ctx).run state
      let (result, state) ← match funPropDecls? with
        | none => runFunProp
        | some decls =>
          let ruleEnv := Cslib.Tactic.modifyLocalScopedState funPropDeclsExt env fun _ => decls
          withEnv ruleEnv runFunProp
      let some result := result | do
        if let some hint := failureHint.getState (← getEnv) then
          if (← hint.get).isNone then
            -- FunProp rendered these strings while its telescope variables were in scope.
            -- Keep its first report, without retaining expressions from its failure cache.
            hint.set state.msgLog.getLast?
        throwError "no compositional plain certificate: {state.msgLog}"
      goal.assign result.proof
      replaceMainGoal []
      return state.cache

open Lean Meta Elab Tactic Mathlib.Meta.FunProp in
/-- Shared compositional backend with a fresh alias-aware raw-premise boundary. The standard
assumption discharger and ordinary transition depth are retained; callers keep their step limit.
Consumers can reuse the same boundary for nested plain deterministic goals. -/
meta def Internal.funPropWithPlainBoundary (maxSteps : Nat) : TacticM Unit := do
  discard <| funPropWithPlainBoundaryCore maxSteps

open Lean Meta Elab Tactic in
/-- `Cslib.Tactic.withFunPropFastPath` specialized to isolate `PolyTime`'s private `failureHint`
collector during fast-path attempts for `polytime` and `ppt`. -/
meta def Internal.withFunPropFastPath (eligible : MVarId → MetaM Bool)
    (attempt : IO.Ref Bool → TacticM Unit) (fallback : TacticM Unit) : TacticM Unit :=
  Cslib.Tactic.withFunPropFastPath eligible attempt fallback (hintExt := some failureHint)

open Lean in
/-- Strip metadata and leading `let` bindings to inspect a body's head expression. -/
private meta partial def stripLetAndMData (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE _ _ _ b _ => stripLetAndMData b
  | e => e

open Lean Mathlib.Meta.FunProp in
/-- Whether `body` depends on one of `inputs` and is a non-class, non-`Prod` structure projection
with no registered `fun_prop` theorem applied to a conditional or constructor (for instance
`(if j = 0 then { ... } else ...).field` or `{ ... }.field`), even through an unreduced beta-redex
left by `zetaReduce`. Constant functions stay eligible for `ComputableInPolyTime.const`, and
projections with any registered `fun_prop` theorem (including transition-certified properties such
as `ComputableInLogSpace`) remain eligible for `fun_prop`. Otherwise `simp` reduces such terms in
milliseconds whereas `fun_prop` would recursively traverse every uncertified structure branch
before failing. -/
private meta def isUncertifiedProjOfCondOrCtor (env : Environment) (inputs : Array Expr)
    (body : Expr) : Bool :=
  if !inputs.any (fun x => body.containsFVar x.fvarId!) then
    false
  else
    let body := stripLetAndMData body
    let proj? : Option (Name × Name × Expr) := match body with
      | .proj structName idx s =>
        ((getStructureInfo? env structName).bind (·.getProjFn? idx)).map fun projFn =>
          (projFn, structName, s)
      | _ => match body.getAppFn.constName? with
        | some fn => match env.getProjectionFnInfo? fn with
          | some info =>
            let args := body.getAppArgs
            if info.numParams < args.size then
              match env.find? info.ctorName with
              | some (.ctorInfo ci) => some (fn, ci.induct, args[info.numParams]!)
              | _ => none
            else none
          | none => none
        | none => none
    match proj? with
    | none => false
    | some (projFn, structName, s) =>
      if structName == ``Prod || isClass env structName then
        false
      else if !((functionTheoremsExt.getState env).theorems.getD projFn {}).isEmpty then
        false
      else
        let s := stripLetAndMData (stripLetAndMData s).headBeta
        s.isAppOf ``ite || s.isAppOf ``dite || s.isAppOf ``cond ||
          match s.getAppFn.constName? with
          | some fn => env.isConstructor fn
          | none => false

open Lean Meta Elab Tactic in
/-- Let composition finish before trying loop specifications. -/
private meta def polytimeFunProp : TacticM Unit := withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  discard <| polytimePredicate target
  if let some stmt := parsePolyTimeStatement? target then
    let env ← getEnv
    if ← withProgramInputAndBody stmt.program fun inputs body =>
        pure (isUncertifiedProjOfCondOrCtor env inputs body) then
      throwError "unreduced structure projection needs simplification first"
  if ← Cslib.Tactic.isFailedFastPath then
    throwError "root goal already failed compositional fast path"
  discard <| funPropWithPlainBoundaryCore 256

namespace Internal

/-- Unary lookup on a framed list, registered in `certificateExt` without adding a duplicate
`fun_prop` rule (`fun_prop` already has polymorphic `ComputableInPolyTime.getElem?` and
`bitsGetElem?`), so Aesop resolves `hlist` (and therefore `encA`) before certifying option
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

/-- Fix a raw bit list's encoding and expose the two growth cases before proof search. -/
theorem plain_foldl_bits_rule {γ β : Type} {encIn : γ ↪ List Bool} {encB : β ↪ List Bool}
    {list : γ → List Bool} {init : γ → β} {step : β → Bool → β}
    (hlist : ComputableInPolyTime list encIn encBits)
    (hinit : ComputableInPolyTime init encIn encB)
    (hstep : ComputableInPolyTime (fun pair : β × Bool => step pair.1 pair.2)
      (encProd encB encBool) encB) {growth : ℕ}
    (hgrowth : ∀ state, (encB (step state false)).length ≤ (encB state).length + growth ∧
      (encB (step state true)).length ≤ (encB state).length + growth) :
    ComputableInPolyTime (fun x => (list x).foldl step (init x)) encIn encB :=
  ComputableInPolyTime.foldl_of_bounded_growth hlist hinit hstep
    (fun state bit => by cases bit; exacts [(hgrowth state).1, (hgrowth state).2])

end Internal

open Lean Meta Elab Tactic in
/-- Resolve the traversed list's encoding before certifying the step. Try a nonincreasing state
bound first, committing to it only after its growth obligation has been proved. -/
private meta def polytimeFold (guard : TacticM Unit → TacticM Unit) : TacticM Unit :=
  withMainContext <| Term.withoutErrToSorry <| withoutRecover do
    let target := (← instantiateMVars (← getMainTarget)).consumeMData
    let some stmt := parsePolyTimeStatement? target
      | throwError "expected a polynomial-time goal"
    let isFold ← withProgramBody stmt.program fun body => pure (body.isAppOf ``List.foldl)
    unless isFold do throwError "expected a list fold"
    guard do
      let rules : Array (TacticM Unit) := #[
        liftMetaTactic fun goal => goal.applyConst ``Internal.plain_foldl_bits_rule,
        -- List interfaces depend on the encoding established by hlist. Retain their goals
        -- until that computation and its callback have fixed the encoding parameters.
        liftMetaTactic fun goal => goal.applyConst
          ``ComputableInPolyTime.foldl_of_bounded_growth { allowSynthFailures := true }]
      for applyRule in rules do
        let saved ← saveState
        try
          applyRule
          evalTactic (← `(tactic| case hlist => solve |
            aesop
              (config :=
                { terminal := true
                  enableSimp := false
                  assumptionTransparency := .reducible })
              (rule_sets := [PolyTime])))
          -- A supplied callback may require a noncanonical element interface for this list.
          -- Match that evidence before recovering an unknown encoding from the representation.
          let some stepGoal ← (← getGoals).findM? fun goal =>
              return (`hstep).isSuffixOf (← goal.getTag)
            | throwError "fold has no callback premise"
          if let some proof ← stepGoal.withContext do
              knownLocalCertificate (← stepGoal.getType) then
            stepGoal.assign proof
          -- A callback which ignores its element cannot recover that element's encoding.
          -- The traversed list's representation supplies it before checking the callback.
          for goal in ← getGoals do
            try synthListInterface goal catch _ => pure ()
          setGoals (← (← getGoals).filterM fun goal => return !(← goal.isAssigned))
          -- Growth and the initializer must use the callback's accumulator representation.
          unless ← stepGoal.isAssigned do Cslib.Tactic.solveTagged `hstep
          let afterList ← saveState
          try
            evalTactic (← `(tactic| case growth => exact 0))
            Cslib.Tactic.solveTagged `hgrowth
          catch _ =>
            afterList.restore
            Cslib.Tactic.solveTagged `hgrowth
          -- Commit only after all callback and growth obligations close.
          evalTactic (← `(tactic| all_goals solve |
            aesop
              (config :=
                { terminal := true
                  enableSimp := false
                  assumptionTransparency := .reducible })
              (rule_sets := [PolyTime])))
          return
        catch _ => saved.restore
      throwError "no supported list encoding"

open Lean Meta Elab Tactic in
/-- Apply the bounded-growth iteration rule once the goal is seen to be an iteration. -/
private meta def polytimeIterate (guard : TacticM Unit → TacticM Unit) : TacticM Unit :=
  withMainContext do
    let target := (← instantiateMVars (← getMainTarget)).consumeMData
    let some stmt := parsePolyTimeStatement? target
      | throwError "expected a polynomial-time goal"
    let isIter ← withProgramBody stmt.program fun body => pure (body.isAppOf ``Nat.iterate)
    unless isIter do throwError "expected an iteration"
    guard <| liftMetaTactic fun goal => do
      goal.applyConst ``ComputableInPolyTime.iterate_of_bounded_growth

attribute [aesop safe apply (rule_sets := [PolyTime])] Nat.le_refl

attribute [aesop norm simp (rule_sets := [PolyTime])] forall_and

open Lean Meta Elab Tactic in
/-- Whether `type` is an efficiency goal (possibly under binders or conjunctions) whose program
body must stay un-normalized until named certificates, local calls and `fun_prop` have tried. -/
private meta partial def isEfficiencyGoal (type : Expr) : Bool :=
  match type.consumeMData with
  | .forallE _ _ body _ => isEfficiencyGoal body
  | .letE _ _ _ body _ => isEfficiencyGoal body
  | e =>
    if e.isAppOfArity ``And 2 then
      isEfficiencyGoal e.getAppArgs[0]! || isEfficiencyGoal e.getAppArgs[1]!
    else
      let fn := e.getAppFn
      fn.isConstOf ``ComputableInPolyTime ||
        fn.isConstOf `Turing.MultiTapeTM.ComputableInLogSpace ||
        fn.isConstOf `Cslib.Probability.IsPPTOn ||
        fn.isConstOf `Cslib.Probability.IsPPT ||
        fn.isConstOf `Cslib.Probability.IsOraclePPTOn ||
        fn.isConstOf `Cslib.Probability.IsOraclePPT

open Lean in
/-- Whether `type` is a closed PPT goal (possibly under binders or conjunctions) whose encoded
samplers `enc _ <$> sample _` must not be fused by monad-map `@[simp]` lemmas. -/
private meta partial def hasClosedPPTGoal (type : Expr) : Bool :=
  match type.consumeMData with
  | .forallE _ _ body _ => hasClosedPPTGoal body
  | .letE _ _ _ body _ => hasClosedPPTGoal body
  | e =>
    if e.isAppOfArity ``And 2 then
      hasClosedPPTGoal e.getAppArgs[0]! || hasClosedPPTGoal e.getAppArgs[1]!
    else
      let fn := e.getAppFn
      fn.isConstOf `Cslib.Probability.IsPPTOn || fn.isConstOf `Cslib.Probability.IsPPT

open Lean Meta Elab Tactic in
/-- Run Aesop-style `simp_all` with the default and `PolyTime` simp sets, failing when nothing
changes or when a metavariable from the goal or context would be dropped. When
`preserveDefinitions` is true, `dsimp`, projection reduction, and `iota`/`zeta` reductions are
disabled so reducible `abbrev` wrappers and projections stay intact while `@[simp]` rewrite lemmas
still normalize associative/structural syntax. -/
private meta def polytimeSimpAll (preserveDefinitions : Bool) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let goalType ← instantiateMVars (← goal.getType)
  let mut goalMVars : Std.HashSet MVarId := {}
  if goalType.hasExprMVar then
    for m in ← getMVars goalType do goalMVars := goalMVars.insert m
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      let dt ← instantiateMVars decl.type
      if dt.hasExprMVar then
        for m in ← getMVars dt do goalMVars := goalMVars.insert m
  let (_, _, simpExt, _, simprocExt) ← Aesop.Frontend.getGlobalRuleSetData `PolyTime
  let closedPPT := hasClosedPPTGoal goalType
  let config : Simp.Config :=
    if preserveDefinitions then
      if closedPPT then
        { zetaDelta := false }
      else
        { dsimp := false, proj := false, iota := false, zeta := false, zetaDelta := false }
    else
      {}
  let ctx ← Simp.mkContext
    (config := config)
    (simpTheorems := #[← simpExt.getTheorems, ← getSimpTheorems])
    (congrTheorems := ← getSimpCongrTheorems)
  let ctx := ctx.setFailIfUnchanged false
  let ctx ← if ctx.config.zetaDelta || preserveDefinitions then pure ctx else do
    let mut thms := ctx.simpTheorems
    if thms.isEmpty then thms := #[{}]
    for decl in ← getLCtx do
      if decl.hasValue && !decl.isImplementationDetail then
        thms := thms.modify 0 (·.addLetDeclToUnfold decl.fvarId)
    pure (ctx.setSimpTheorems thms)
  let ctx ← do
    let mut erased : Array Name := #[]
    if closedPPT then
      erased := #[
        `bind_map_left, `LawfulMonad.bind_pure_comp,
        `Functor.map_map, `LawfulMonad.map_map, `map_bind,
        `PFunctor.FreeM.bind_pure_comp, `PFunctor.FreeM.map_bind]
    if isEfficiencyGoal goalType then
      if (goalType.find? (·.isConstOf ``List.headD)).isSome then
        erased := erased.push `List.headD_eq_head?_getD
      if (goalType.find? (·.isConstOf ``List.all)).isSome then
        erased := erased.push `List.all_eq_true
    if preserveDefinitions then
      erased := erased ++ #[`List.isEmpty_iff] ++
        (← Cslib.Tactic.foldedEncodingSimpLemmas goal)
    if erased.isEmpty then
      pure ctx
    else
      -- Note: `eraseCore` silently ignores names that are not in the simp theorem set.
      let thms := ctx.simpTheorems.map fun t =>
        erased.foldl (init := t) fun acc nm => acc.eraseCore (.decl nm)
      pure (ctx.setSimpTheorems thms)
  let simprocs := #[← simprocExt.getSimprocs, ← Simp.getSimprocs]
  let preState ← saveState
  let simpResult ←
    if preserveDefinitions then
      Lean.Meta.simpAll goal ctx simprocs
    else
      Cslib.Tactic.withoutEncodingGuard (Lean.Meta.simpAll goal ctx simprocs)
  match simpResult with
  | (none, _) =>
    if ← goalMVars.toList.anyM fun m => not <$> m.isAssignedOrDelayedAssigned then
      preState.restore
      throwError "polytime simp dropped goal metavariables"
    replaceMainGoal []
  | (some newGoal, _) =>
    if newGoal == goal then
      throwError "polytime simp left goal unchanged"
    if closedPPT || !goalMVars.isEmpty then
      -- `Lean.Meta.simpAll` cannot clear a rewritten hypothesis whose fvar still sits in an
      -- unassigned metavariable's local context, so it leaves the old hypothesis and appends a
      -- simplified copy; drop newly appended duplicates and detect no-op passes.
      let collectDecls (m : MVarId) : MetaM (Array (FVarId × Expr × Option Expr)) :=
        m.withContext do
          let mut out := #[]
          for d in ← getLCtx do
            unless d.isImplementationDetail do
              let t ← instantiateMVars d.type
              let v ← d.value?.mapM instantiateMVars
              out := out.push (d.fvarId, t, v)
          return out
      let oldDecls ← collectDecls goal
      let mut oldCounts : Std.HashMap (Expr × Option Expr) Nat := {}
      for (_, t, v) in oldDecls do
        let pair := (t, v)
        oldCounts := oldCounts.insert pair (oldCounts.getD pair 0 + 1)
      let mut cleanedGoal := newGoal
      let mut seenCounts : Std.HashMap (Expr × Option Expr) Nat := {}
      let mut dupIds : Array FVarId := #[]
      for (fid, t, v) in ← collectDecls newGoal do
        let pair := (t, v)
        let oldCount := oldCounts.getD pair 0
        let seenCount := seenCounts.getD pair 0
        if seenCount < max 1 oldCount then
          seenCounts := seenCounts.insert pair (seenCount + 1)
        else
          dupIds := dupIds.push fid
      for fid in dupIds.reverse do
        cleanedGoal ← cleanedGoal.tryClear fid
      let newType ← cleanedGoal.withContext do instantiateMVars (← cleanedGoal.getType)
      if goalType == newType then
        let newDecls ← collectDecls cleanedGoal
        let mut newSet : Std.HashSet (Expr × Option Expr) := {}
        for (_, t, v) in newDecls do
          newSet := newSet.insert (t, v)
        let sameSet :=
          newSet.size == oldCounts.size &&
          oldCounts.fold (init := true) fun ok p _ => ok && newSet.contains p
        if sameSet then
          preState.restore
          throwError "polytime simp left goal unchanged"
      replaceMainGoal [cleanedGoal]
    else
      replaceMainGoal [newGoal]

open Lean Meta Elab Tactic in
/-- Normalize side goals with full `simp_all`, while preserving reducible wrappers, projections,
and `match`/`let` terms on efficiency goals until certificates and composition have tried. -/
@[aesop norm 10 tactic (rule_sets := [PolyTime])]
private meta def polytimeNormSimp : TacticM Unit := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  polytimeSimpAll (isEfficiencyGoal target)

open Lean Meta Elab Tactic in
/-- Fallback full `simp_all` on an efficiency goal only after un-normalized certificates, local
calls, `fun_prop`, and structural rules have failed. -/
@[aesop unsafe 10% tactic (rule_sets := [PolyTime])]
private meta def polytimeSimpFallback : TacticM Unit := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  unless isEfficiencyGoal target do throwError "expected an efficiency goal"
  polytimeSimpAll false

-- Keep inexpensive structural successes and failures when no local certificate competes.
-- Aesop postpones safe rules that assign encoding metavariables. Complementary guards avoid
-- duplicating those alternatives while retaining decomposition if a local certificate fails.
@[aesop safe -25 tactic (rule_sets := [PolyTime])
  (index := [target ComputableInPolyTime _ _ _])]
private meta def polytimeConstructFast : Lean.Elab.Tactic.TacticM Unit :=
  Lean.Elab.Tactic.withMainContext do
    polytimeConstruct withoutLocalCall

@[aesop safe -20 tactic (rule_sets := [PolyTime])
  (index := [target ComputableInPolyTime _ _ _])]
private meta def polytimeFunPropFast : Lean.Elab.Tactic.TacticM Unit :=
  Lean.Elab.Tactic.withMainContext do
    if (← plainConditionalRules? (← Lean.Elab.Tactic.getMainTarget)).isSome then
      throwError "conditional alternatives precede generic composition"
    withoutLocalCall polytimeFunProp

@[aesop safe 50 tactic (rule_sets := [PolyTime])
  (index := [target ComputableInPolyTime _ _ _])]
private meta def polytimeFoldFast : Lean.Elab.Tactic.TacticM Unit :=
  polytimeFold withoutLocalCall

@[aesop safe tactic (rule_sets := [PolyTime])
  (index := [target ComputableInPolyTime _ _ _])]
private meta def polytimeIterateFast : Lean.Elab.Tactic.TacticM Unit :=
  polytimeIterate withoutLocalCall

@[aesop unsafe 95% tactic (rule_sets := [PolyTime])
  (index := [target ComputableInPolyTime _ _ _])]
private meta def polytimeConstructAlternative : Lean.Elab.Tactic.TacticM Unit :=
  Lean.Elab.Tactic.withMainContext do
    polytimeConstruct withLocalCall

@[aesop unsafe 90% tactic (rule_sets := [PolyTime])
  (index := [target ComputableInPolyTime _ _ _])]
private meta def polytimeFunPropAlternative : Lean.Elab.Tactic.TacticM Unit :=
  Lean.Elab.Tactic.withMainContext do
    if (← plainConditionalRules? (← Lean.Elab.Tactic.getMainTarget)).isSome then
      polytimeFunProp
    else
      withLocalCall polytimeFunProp

@[aesop unsafe 85% tactic (rule_sets := [PolyTime])
  (index := [target ComputableInPolyTime _ _ _])]
private meta def polytimeFoldAlternative : Lean.Elab.Tactic.TacticM Unit :=
  polytimeFold withLocalCall

@[aesop unsafe 85% tactic (rule_sets := [PolyTime])
  (index := [target ComputableInPolyTime _ _ _])]
private meta def polytimeIterateAlternative : Lean.Elab.Tactic.TacticM Unit :=
  polytimeIterate withLocalCall

/-- Prove a polynomial-time certificate from known routines and controlled loop rules.

`polytime [f, g]` first unfolds the definitions `f` and `g` in the goal. Before searching, every
form also replaces local encoding `let`s (`let E := encProd encUnary encBits`) by their values
and adds the certificates stored in fields of local structures, such as `S.encrypt_ppt` for a
scheme `S` or `h.guess` for an admissibility hypothesis `h`, as local facts. -/
-- Unfold only reducible aliases when comparing assumptions. Ordinary program definitions may
-- contain large fixed enumerations; their named certificates should be tried before unfolding.
syntax (name := polytimeTactic) "polytime" (" [" ident,* "]")? : tactic

open Lean Meta in
/-- Plain deterministic goals without top-level conditionals, loops, or uncertified projections
of conditionals/constructors can attempt `fun_prop` directly before booting `aesop`. -/
private meta def polytimeFastEligible (goal : MVarId) : MetaM Bool := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let some stmt := parsePolyTimeStatement? target | return false
  if (← plainConditionalRules? target).isSome then return false
  let env ← getEnv
  withProgramInputAndBody stmt.program fun inputs body =>
    return !(body.isAppOf ``List.foldl || body.isAppOf ``Nat.iterate ||
      isUncertifiedProjOfCondOrCtor env inputs body)

open Lean Meta Elab Tactic in
/-- Peel top-level constructors (`++`, `::`, `Prod.mk`) on the main goal via `polytimeConstruct`
before calling `fun_prop` on each leaf, avoiding overloaded `++`/`::` encoding guesses in
`fun_prop` and reusing the `fun_prop` proof cache across sibling leaves. Marks `ranRoot` only
when no constructor was peeled and `fun_prop` ran directly on the unmodified root goal. -/
private meta def polytimeFastAttempt (ranRoot : IO.Ref Bool) : TacticM Unit := do
  let main ← getMainGoal
  let mut queue : List MVarId := [main]
  let mut leaves : List MVarId := []
  let mut listGoals : List MVarId := []
  let mut peeled := false
  while let goal :: rest := queue do
    queue := rest
    let target ← goal.withContext do instantiateMVars (← goal.getType)
    if target.isAppOf ``ListEncoding || target.isAppOf ``SizedListEncoding then
      listGoals := goal :: listGoals
      continue
    setGoals [goal]
    let beforeConstruct ← saveState
    let split? ←
      try
        polytimeConstruct id
        pure (some (← getGoals))
      catch _ =>
        beforeConstruct.restore
        pure none
    match split? with
    | some subgoals =>
      peeled := true
      queue := subgoals ++ queue
    | none => leaves := goal :: leaves
  if !peeled then
    ranRoot.set true
  let mut fpCache : Simp.Cache := {}
  for goal in leaves.reverse do
    unless ← goal.isAssigned do
      setGoals [goal]
      fpCache ← funPropWithPlainBoundaryCore 256 fpCache
  for goal in listGoals.reverse do
    unless ← goal.isAssigned do
      synthListInterface goal
  setGoals []

open Lean Elab Tactic in
/-- Elaborate `polytime`: prepare the goal, try a bounded compositional fast path on plain goals,
and fall back to the `PolyTime` Aesop rule set. If certified-program folding took effect and search
fails (for instance on a parametric definition whose registered certificate applies only to one
specialization), retry once with only primitive encodings folded. -/
@[tactic polytimeTactic] meta def evalPolytime : Tactic := fun stx => do
  let hints := match stx with
    | `(tactic| polytime [$hints,*]) => hints.getElems
    | _ => #[]
  withMainContext do prepareCertificateGoal hints
  let runAttempt (guardPrograms : Bool) (blockedRef? : Option (IO.Ref Bool)) : TacticM Unit :=
    Internal.withFailureHint "polytime" do
      let env ← getEnv
      let env := match rawPremiseCache.getState env with
        | some state =>
          rawPremiseCache.setState env (some { state with
            guardCertifiedPrograms := guardPrograms
            blockedAnyProgram := blockedRef? })
        | none => env
      withEnv env do
        let blocked ← withMainContext do
          certifiedProgramConstants (← instantiateMVars (← getMainTarget))
        Cslib.Tactic.withEncodingGuard (extraBlocked := blocked) do
          Internal.withFunPropFastPath polytimeFastEligible polytimeFastAttempt do
            Internal.withPlainRuleCache do
              evalTactic (← `(tactic| solve |
                aesop
                  (config :=
                    { terminal := true
                      enableSimp := false
                      assumptionTransparency := .reducible })
                  (rule_sets := [PolyTime])))
  Internal.withPlainRuleMemo do
    let saved ← saveState
    let blockedRef ← IO.mkRef false
    try
      runAttempt true (some blockedRef)
    catch ex =>
      if ex.isInterrupt || ex.isRuntime then throw ex
      if ← blockedRef.get then
        saved.restore
        runAttempt false none
      else
        throw ex

end Cslib.Tactic.PolyTime
