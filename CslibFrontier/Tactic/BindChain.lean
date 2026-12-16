/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Norm
public meta import Lean.Elab.Tactic

/-!
# Shared normalization and reordering of probabilistic bind chains

The proof-producing core of `pmf_swap`, `pmf_hoist`, and `peel_binds`. It normalizes monadic
notation and nested binds at the heads it visits, without unfolding named programs or rewriting the
rest of a chain, matches independent samples by their distributions, and constructs the equality
moving a selected sample to the front. Custom samplers
supply their commutation lemmas; relation-specific peeling and support witnesses stay in the
calling tactic.
-/

public meta section

namespace Cslib.Tactic.BindChain

open Lean Meta Elab Tactic

/-- Iterate `cleanupAnnotations` and `headBeta` to a fixpoint so beta-exposed metadata (such as
`no_index`) cannot survive at the head of an expression. -/
private partial def stripBetaAnnotations (e : Expr) : Expr :=
  let e' := e.cleanupAnnotations.headBeta.cleanupAnnotations
  if Expr.equal e' e then e' else stripBetaAnnotations e'

/-- Head-beta-reduce and substitute top-level `let` bindings, local `let` `fvar`s of `PMF` type,
and single-branch structure matchers (e.g. `fun ⟨a, b⟩ => ...`) at the root of `e` (definitionally
equal by `beta`/`zeta`/`zetaDelta`/structure eta). -/
partial def stripSpineLetsM (e : Expr) : MetaM Expr := do
  let e' := stripBetaAnnotations e
  match e' with
  | .letE _ _ val body _ => stripSpineLetsM (body.instantiate1 val)
  | .fvar fvarId =>
    let decl ← fvarId.getDecl
    if let some val := decl.value? then
      if (← whnfR decl.type).isAppOf ``PMF then
        return ← stripSpineLetsM val
    return e'
  | _ =>
    if e'.isApp then
      if let .const n _ := e'.getAppFn.consumeMData then
        if isMatcherCore (← getEnv) n then
          if let some app ← matchMatcherApp? e' then
            if app.alts.size == 1 && app.discrs.size == 1 then
              if let .reduced eRed ← reduceMatcher? e' then
                return ← stripSpineLetsM eRed
    return e'

/-- Cast a proof `h : a' = b'` to `a = b` when `a ≡ a'` and `b ≡ b'` definitionally. -/
def castEqProof (a b h : Expr) : MetaM Expr := do
  mkExpectedTypeHint h (← mkEq a b)

/-- Compose optional equality proofs `e₀ = e₁` and `e₁ = e₂`. -/
def chainEqOpt (e₀ e₂ : Expr) (h₁? h₂? : Option Expr) : MetaM (Option Expr) := do
  match h₁?, h₂? with
  | none, none => return none
  | some h₁, none => return some (← castEqProof e₀ e₂ h₁)
  | none, some h₂ => return some (← castEqProof e₀ e₂ h₂)
  | some h₁, some h₂ => return some (← castEqProof e₀ e₂ (← mkEqTrans h₁ h₂))

/-- Cast `h : a' = b'` to `a = b` only when the endpoints differ (including binder names and
annotations), avoiding redundant `mkEq` + `id` wrappers when endpoints already match exactly. -/
private def castIfNeeded (a b a' b' h : Expr) : MetaM Expr :=
  if Expr.equal a a' && Expr.equal b b' then return h else castEqProof a b h

/-- Extract the universe level `u` when `e` is `PMF.{u}`. -/
private def pmfLevel? (e : Expr) : Option Level :=
  match e.cleanupAnnotations with
  | .const ``PMF [u] => some u
  | _ => none

/-- Extract universe levels `[u, v]` from a `PMF.bind` or `PMF.map` application. -/
private def pmfLevels2? (e : Expr) : Option (Level × Level) :=
  match e.getAppFn.consumeMData with
  | .const _ [u, v] => some (u, v)
  | _ => none

/-- Extract the universe level `[u]` from a `PMF.pure` or `Cslib.ProbComp.eval` application. -/
private def pmfLevel1? (e : Expr) : Option Level :=
  match e.getAppFn.consumeMData with
  | .const _ [u] => some u
  | _ => none

/-- Check that `inst` matches the canonical instance `canon` (fast `==`, falling back to
`.instances` `isDefEq` so non-defeq custom instances never produce ill-typed proofs). -/
private def isCanonInst (inst canon : Expr) : MetaM Bool := do
  if inst.cleanupAnnotations == canon then return true
  withNewMCtxDepth <| withReducibleAndInstances <| isDefEq inst canon

private def pmfBindInst (u : Level) : Expr :=
  mkApp2 (mkConst ``Monad.toBind [u, u]) (mkConst ``PMF [u]) (mkConst ``PMF.instMonad [u])

private def pmfPureInst (u : Level) : Expr :=
  let pmf := mkConst ``PMF [u]
  mkApp2 (mkConst ``Applicative.toPure [u, u]) pmf
    (mkApp2 (mkConst ``Monad.toApplicative [u, u]) pmf (mkConst ``PMF.instMonad [u]))

private def pmfFunctorInst (u : Level) : Expr :=
  let pmf := mkConst ``PMF [u]
  mkApp2 (mkConst ``Applicative.toFunctor [u, u]) pmf
    (mkApp2 (mkConst ``Monad.toApplicative [u, u]) pmf (mkConst ``PMF.instMonad [u]))

private def unifPFunctorExpr : Expr :=
  mkApp2 (mkConst ``PFunctor.mk [.zero, .zero]) (mkConst ``Nat) (mkConst ``Cslib.unifSpec)

/-- Check that monad head `m` is `Cslib.ProbComp.{u}` up to reducible unfolding. -/
private def isProbCompMonad (u : Level) (m : Expr) : MetaM Bool := do
  let m0 := m.cleanupAnnotations
  let pc := mkConst ``Cslib.ProbComp [u]
  if m0 == pc then return true
  withNewMCtxDepth <| withReducible <| isDefEq m0 pc

/-- Build `PMF.bind p k` directly from inferred `PMF` universe levels and domain/codomain types
without calling `mkAppM` unification. -/
private def mkPMFBindDirect (p k : Expr) : MetaM Expr := do
  let pTy ← whnfR (← inferType p)
  if pTy.isAppOfArity ``PMF 1 then
    if let some u := pmfLevel1? pTy then
      let α := pTy.appArg!
      let kTy ← whnf (← inferType k)
      if let .forallE _ _ body _ := kTy then
        if !body.hasLooseBVar 0 then
          let bWhnf ← whnfR body
          if bWhnf.isAppOfArity ``PMF 1 then
            if let some v := pmfLevel1? bWhnf then
              return mkApp4 (mkConst ``PMF.bind [u, v]) α bWhnf.appArg! p k
  mkAppM ``PMF.bind #[p, k]

/-- Check whether continuation `f0` is `PMF.pure`, canonical `Pure.pure` on `PMF`, or
`fun x => pure x`. -/
private def isPureIdCont (f0 : Expr) : MetaM Bool := do
  if f0.isAppOfArity ``PMF.pure 1 then
    return true
  if f0.isAppOfArity ``Pure.pure 3 then
    let fargs := f0.getAppArgs
    if let some u := pmfLevel? fargs[0]! then
      return ← isCanonInst fargs[1]! (pmfPureInst u)
    return false
  match f0 with
  | .lam n dom body _ =>
    withLocalDeclD n dom fun x => do
      let b ← stripSpineLetsM (body.instantiate1 x)
      let arg? ←
        if b.isAppOfArity ``PMF.pure 2 then pure (some (b.getAppArgs[1]!))
        else if b.isAppOfArity ``Pure.pure 4 then
          let bargs := b.getAppArgs
          if let some u := pmfLevel? bargs[0]! then
            if ← isCanonInst bargs[1]! (pmfPureInst u) then
              pure (some bargs[3]!)
            else pure none
          else pure none
        else pure none
      match arg? with
      | some arg =>
        if arg == x then pure true
        else withNewMCtxDepth <| withReducible <| isDefEq arg x
      | none => pure false
  | _ => return false

/-- Perform one head-reduction step on `Cslib.ProbComp.eval prog` (`eval_bind`, `eval_map`, or
`eval_pure`), constructing terms and optional proofs directly from universe level `u`. -/
private def normalizeProbCompEvalStep? (u : Level) (e0 : Expr) (needProof : Bool) :
    MetaM (Option (Expr × Option Expr)) := do
  let prog0 ← stripSpineLetsM (e0.getAppArgs[1]!)
  if prog0.isAppOfArity ``Bind.bind 6 then
    let pargs := prog0.getAppArgs
    if ← isProbCompMonad u pargs[0]! <&&>
        isCanonInst pargs[1]!
          (mkApp (mkConst ``PFunctor.FreeM.instBind [.zero, .zero, u]) unifPFunctorExpr) then
      let α₀ := pargs[2]!; let β₀ := pargs[3]!; let m := pargs[4]!; let k := pargs[5]!
      let xName := match k.cleanupAnnotations with
        | .lam n _ _ _ => n
        | _ => `x
      let evalM := mkApp2 (mkConst ``Cslib.ProbComp.eval [u]) α₀ m
      let newLam ← withLocalDecl xName .default α₀ fun x => do
        let kx := (mkApp k x).headBeta
        mkLambdaFVars #[x] (mkApp2 (mkConst ``Cslib.ProbComp.eval [u]) β₀ kx)
      let rhs := mkApp4 (mkConst ``PMF.bind [u, u]) α₀ β₀ evalM newLam
      let hStep? := if needProof then
        some (mkApp4 (mkConst ``Cslib.ProbComp.eval_bind [u]) α₀ β₀ m k)
      else none
      return some (rhs, hStep?)
  if prog0.isAppOfArity ``Functor.map 6 then
    let pargs := prog0.getAppArgs
    if ← isProbCompMonad u pargs[0]! <&&>
        isCanonInst pargs[1]!
          (mkApp (mkConst ``PFunctor.FreeM.instFunctor [.zero, .zero, u]) unifPFunctorExpr) then
      let α₀ := pargs[2]!; let β₀ := pargs[3]!; let g := pargs[4]!; let m := pargs[5]!
      let rhs := mkApp4 (mkConst ``PMF.map [u, u]) α₀ β₀ g
        (mkApp2 (mkConst ``Cslib.ProbComp.eval [u]) α₀ m)
      let hEval? := if needProof then
        some (mkApp4 (mkConst ``Cslib.ProbComp.eval_map [u]) α₀ β₀ g m)
      else none
      return some (rhs, hEval?)
  if prog0.isAppOfArity ``Pure.pure 4 then
    let pargs := prog0.getAppArgs
    if ← isProbCompMonad u pargs[0]! <&&>
        isCanonInst pargs[1]!
          (mkApp (mkConst ``PFunctor.FreeM.instPure [.zero, .zero, u]) unifPFunctorExpr) then
      let α₀ := pargs[2]!; let a := pargs[3]!
      let rhs := mkApp2 (mkConst ``PMF.pure [u]) α₀ a
      let hEval? := if needProof then
        some (mkApp2 (mkConst ``Cslib.ProbComp.eval_pure [u]) α₀ a)
      else none
      return some (rhs, hEval?)
  return none

/-- Reduce `PMF.bind p0 f` by one head step when `p0` is `PMF.bind`, `PMF.pure`, or `PMF.map`,
constructing terms and optional proofs directly from universe levels `v, w`. -/
private def normalizePMFBindSourceStep? (v w : Level) (cur β γ p0 f : Expr) (needProof : Bool) :
    MetaM (Option (Expr × Option Expr)) := do
  if p0.isAppOfArity ``PMF.bind 4 then
    if let some (u, _) := pmfLevels2? p0 then
      let pargs := p0.getAppArgs
      let α₀ := pargs[0]!; let q := pargs[2]!; let g := pargs[3]!
      -- Preserve `g`'s user binder name in the reassociated lambda.
      let xName := match g.cleanupAnnotations with
        | .lam n _ _ _ => n
        | _ => `x
      let newLam ← withLocalDecl xName .default α₀ fun x => do
        let gx := (mkApp g x).headBeta
        mkLambdaFVars #[x] (mkApp4 (mkConst ``PMF.bind [v, w]) β γ gx f)
      let rhs := mkApp4 (mkConst ``PMF.bind [u, w]) α₀ γ q newLam
      let hStep? ← if needProof then
        let hAssoc := mkApp6 (mkConst ``PMF.bind_bind [u, v, w]) α₀ β γ q g f
        pure (some (← castEqProof cur rhs hAssoc))
      else pure none
      return some (rhs, hStep?)
  if p0.isAppOfArity ``PMF.pure 2 then
    let a := p0.getAppArgs[1]!
    let rhs := (mkApp f a).headBeta
    let hStep? ← if needProof then
      let hPure := mkApp4 (mkConst ``PMF.pure_bind [v, w]) β γ a f
      pure (some (← castEqProof cur rhs hPure))
    else pure none
    return some (rhs, hStep?)
  if p0.isAppOfArity ``PMF.map 4 then
    if let some (u, _) := pmfLevels2? p0 then
      let margs := p0.getAppArgs
      let α₀ := margs[0]!; let g := margs[2]!; let q := margs[3]!
      let xName := match g.cleanupAnnotations with
        | .lam n _ _ _ => n
        | _ => match f.cleanupAnnotations with
          | .lam n _ _ _ => n
          | _ => `x
      let compName := if xName.isAnonymous then `x else xName
      let newLam ← withLocalDecl compName .default α₀ fun x => do
        let gx := (mkApp g x).headBeta
        mkLambdaFVars #[x] (mkApp f gx).headBeta
      let rhs := mkApp4 (mkConst ``PMF.bind [u, w]) α₀ γ q newLam
      let hStep? ← if needProof then
        let hMap := mkApp6 (mkConst ``PMF.bind_map [u, v, w]) α₀ β γ q g f
        pure (some (← castEqProof cur rhs hMap))
      else pure none
      return some (rhs, hStep?)
  return none

/-- Drop a constant (`PMF.bind_const`) or identity (`PMF.bind_pure`) continuation on
`PMF.bind p' f`, constructing optional proofs directly from universe levels `v, w`. -/
private def tryDropConstOrPureBindStep? (v w : Level) (cur β γ p' f : Expr) (needProof : Bool) :
    MetaM (Option (Expr × Option Expr)) := do
  let f0 := f.cleanupAnnotations
  if let .lam _ _ body _ := f0 then
    if !body.hasLooseBVar 0 then
      let hStep? ← if needProof then
        pure (some (← castEqProof cur body
          (mkApp4 (mkConst ``PMF.bind_const [v, w]) β γ p' body)))
      else pure none
      return some (body, hStep?)
  if ← isPureIdCont f0 then
    let hStep? ← if needProof then
      pure (some (← castEqProof cur p' (mkApp2 (mkConst ``PMF.bind_pure [v]) β p')))
    else pure none
    return some (p', hStep?)
  return none

/-- Internal head normalization shared by proof-producing (`needProof := true`) and read-only
search (`needProof := false`) traversals, constructing `PMF` and `ProbComp` terms and proofs
directly from their known universe levels and type arguments without `mkAppM` unification. -/
private partial def normalizeBindHeadCore (e : Expr) (preserveMap := false)
    (dropConstBind := false) (needProof := true) : MetaM (Expr × Option Expr) := do
  let e0 ← stripSpineLetsM e
  if e0.isAppOfArity ``Bind.bind 6 then
    let args := e0.getAppArgs
    if let some u := pmfLevel? args[0]! then
      if ← isCanonInst args[1]! (pmfBindInst u) then
        let eBind := mkApp4 (mkConst ``PMF.bind [u, u]) args[2]! args[3]! args[4]! args[5]!
        let (eFinal, h?) ← normalizeBindHeadCore eBind preserveMap dropConstBind needProof
        if !needProof then return (eFinal, none)
        let h? ← match h? with
          | some h => pure (some (← castEqProof e eFinal h))
          | none =>
            if Expr.equal e eFinal then pure none
            else pure (some (← castEqProof e eFinal (← mkEqRefl eFinal)))
        return (eFinal, h?)
  if e0.isAppOfArity ``Pure.pure 4 then
    let args := e0.getAppArgs
    if let some u := pmfLevel? args[0]! then
      if ← isCanonInst args[1]! (pmfPureInst u) then
        let result := mkApp2 (mkConst ``PMF.pure [u]) args[2]! args[3]!
        if !needProof then return (result, none)
        return (result, some (← castEqProof e result (← mkEqRefl result)))
  if e0.isAppOfArity ``Functor.map 6 then
    let args := e0.getAppArgs
    if let some u := pmfLevel? args[0]! then
      if ← isCanonInst args[1]! (pmfFunctorInst u) then
        let mapped := mkApp4 (mkConst ``PMF.map [u, u]) args[2]! args[3]! args[4]! args[5]!
        let (result, h?) ← normalizeBindHeadCore mapped preserveMap dropConstBind needProof
        if !needProof then return (result, none)
        let h ← match h? with
          | some h => pure h
          | none => mkEqRefl result
        return (result, some (← castEqProof e result h))
  if !preserveMap && e0.isAppOfArity ``PMF.map 4 then
    if let some (u, v) := pmfLevels2? e0 then
      let args := e0.getAppArgs
      let α := args[0]!; let β := args[1]!; let g := args[2]!
      let g0 := g.cleanupAnnotations
      let name := if let .lam n .. := g0 then n else `x
      let cont ← withLocalDeclD name α fun x => do
        mkLambdaFVars #[x] (mkApp2 (mkConst ``PMF.pure [v]) β (g0.beta #[x]))
      let bound := mkApp4 (mkConst ``PMF.bind [u, v]) α β args[3]! cont
      let (result, h?) ← normalizeBindHeadCore bound preserveMap dropConstBind needProof
      if !needProof then return (result, none)
      let h ← match h? with
        | some h => pure h
        | none => mkEqRefl result
      return (result, some (← castEqProof e result h))
  if e0.isAppOfArity ``Cslib.ProbComp.eval 2 then
    if let some u := pmfLevel1? e0 then
      if let some (rhs, hStep?) ← normalizeProbCompEvalStep? u e0 needProof then
        let (eFinal, hRest?) ← normalizeBindHeadCore rhs preserveMap dropConstBind needProof
        if !needProof then return (eFinal, none)
        return (eFinal, ← chainEqOpt e eFinal hStep? hRest?)
      return (e, none)
  if e0.isAppOfArity ``PMF.bind 4 then
    if let some (v, w) := pmfLevels2? e0 then
      let args := e0.getAppArgs
      let β := args[0]!; let γ := args[1]!; let p := args[2]!; let f := args[3]!
      let (p', hp?) ← normalizeBindHeadCore p (preserveMap := true)
        (dropConstBind := dropConstBind) (needProof := needProof)
      let mut cur := e0
      let mut hCur? : Option Expr := none
      if p' != p || hp?.isSome then
        let cur' := mkApp4 (mkConst ``PMF.bind [v, w]) β γ p' f
        if needProof then
          if let some hp := hp? then
            let hCongr ← mkCongrArg (mkApp2 (mkConst ``PMF.bind [v, w]) β γ) hp
            let hStep ← mkCongrFun hCongr f
            hCur? := some (← castIfNeeded e cur' e0 cur' hStep)
        cur := cur'
      let p0 ← stripSpineLetsM p'
      if let some (rhs, hStep?) ← normalizePMFBindSourceStep? v w cur β γ p0 f needProof then
        let (eFinal, hRest?) ← normalizeBindHeadCore rhs preserveMap dropConstBind needProof
        if !needProof then return (eFinal, none)
        let hTot? ← chainEqOpt e rhs hCur? hStep?
        return (eFinal, ← chainEqOpt e eFinal hTot? hRest?)
      if dropConstBind then
        if let some (rhs, hStep?) ← tryDropConstOrPureBindStep? v w cur β γ p' f needProof then
          let (eFinal, hRest?) ← normalizeBindHeadCore rhs preserveMap dropConstBind needProof
          if !needProof then return (eFinal, none)
          let hTot? ← chainEqOpt e rhs hCur? hStep?
          return (eFinal, ← chainEqOpt e eFinal hTot? hRest?)
      if !needProof then return (cur, none)
      if cur != e && hCur?.isNone then
        return (cur, some (← castEqProof e cur (← mkEqRefl cur)))
      return (cur, hCur?)
  if !needProof then return (e0, none)
  if e0 != e then
    return (e0, some (← castEqProof e e0 (← mkEqRefl e0)))
  return (e0, none)

/-- Normalize only the outer head of a `PMF` expression into `PMF.bind`
without unfolding named user definitions or traversing continuation bodies. Keep a source map
intact with `preserveMap` so its enclosing bind can apply `PMF.bind_map` directly. When
`dropConstBind` is true, also drop constant continuations (`PMF.bind_const`) and identity binds
(`PMF.bind_pure`). -/
def normalizeBindHead (e : Expr) (preserveMap := false) (dropConstBind := false) :
    MetaM (Expr × Option Expr) :=
  normalizeBindHeadCore e preserveMap dropConstBind (needProof := true)

/-- The head of an application, for a cheap test that an expression may be a sampler. -/
inductive HeadKey where
  /-- A constant. -/
  | const (n : Name)
  /-- A local variable. -/
  | fvar (x : FVarId)
  deriving BEq

/-- The head of the application `e`, if it is a constant or a local variable. -/
private def headKey? (e : Expr) : Option HeadKey :=
  match e.getAppFn.consumeMData with
  | .const n _ => some (.const n)
  | .fvar x => some (.fvar x)
  | _ => none

/-- A commutation lemma `μ.bind (fun b => F (k b)) = F (fun a => μ.bind fun b => k b a)`, which
lets an independent sample of any `μ` move past the sampler `F`. -/
structure Comm where
  /-- The lemma, with its metavariables abstracted. -/
  thm : AbstractMVarsResult
  /-- The lemma as written, for messages. -/
  stx : Syntax
  /-- The head of the sampler `F`. -/
  key : HeadKey
  /-- The number of arguments of the sampler `F`. -/
  arity : Nat

/-- The sampler rules shared by matching and proof-producing reordering. -/
structure Context where
  /-- Rules commuting independent distributions with custom samplers. -/
  comms : Array Comm := #[]
  /-- Optional rule for commuting two custom samplers `F`, `G`, with continuation `k`.
  Its result proves `F (fun a => G (k a)) = G (fun b => F (fun a => k a b))`. -/
  swapSamplers? : Option (Expr → Expr → Expr → MetaM Expr) := none
  /-- Whether head normalization drops constant (`PMF.bind_const`) and identity (`PMF.bind_pure`)
  binds. Kept `false` by default so partial peeling (`pmf_swap with`, `peel_binds`) preserves
  explicitly paired dummy samples. -/
  dropConstBind : Bool := false
  /-- Tactic name prefix used in diagnostic messages. -/
  tacticName : String := "pmf_swap"

/-- The proof of the commutation lemma `c` applied to fresh metavariables, its two sides, and the
metavariables. -/
private def Comm.inst (c : Comm) (tacticName : String := "pmf_swap") :
    MetaM (Expr × Expr × Expr × Array Expr) := do
  let (ms, _, pf) ← openAbstractMVarsResult c.thm
  let (xs, _, ty) ← forallMetaTelescopeReducing (← instantiateMVars (← inferType pf))
  let some (_, lhs, rhs) := (← instantiateMVars ty).cleanupAnnotations.eq?
    | throwError "{tacticName}: {c.stx} is not an equation"
  return (mkAppN pf xs, lhs, rhs, ms ++ xs)

/-- The sampler `F` of a commutation lemma with sides `lhs` and `rhs`, of the form
`μ.bind (fun b => F (k b)) = F (fun a => μ.bind fun b => k b a)`. -/
private def samplerOf? (lhs rhs : Expr) : Option Expr := do
  let some (_, _, _, .lam _ _ body _) := lhs.app4? ``PMF.bind | none
  let .app F _ := body | none
  if F.hasLooseBVars then none
  let .app F' (.lam ..) := rhs | none
  if F' != F then none
  if F.getAppFn.isMVar then none
  return F

/-- Check the shape of a sampler commutation lemma, retaining its syntax for diagnostics. -/
def commOfExpr (pf : Expr) (stx : Syntax) (tacticName : String := "pmf_swap") : MetaM Comm := do
  let thm ← abstractMVars pf
  let c : Comm := { thm, stx, key := .const .anonymous, arity := 0 }
  let shape : Option (HeadKey × Nat) ← withNewMCtxDepth do
    let (_, lhs, rhs, _) ← c.inst tacticName
    return (samplerOf? lhs rhs).bind fun F => (headKey? F).map (·, F.getAppNumArgs)
  let some (key, arity) := shape
    | throwErrorAt stx "{tacticName}: {stx} is not a commutation lemma for a sampler `F`.\n\
        The expected form is\n  μ.bind (fun b => F (k b)) = F (fun a => μ.bind fun b => k b a)\n\
        for every distribution `μ`."
  return { c with key, arity }

/-- Elaborate a commutation lemma supplied by a tactic caller. -/
def elabComm (stx : Syntax) (tacticName : String := "pmf_swap") : TacticM Comm := do
  withTheReader Term.Context (fun ctx => { ctx with ignoreTCFailures := true }) <|
    Term.withoutModifyingElabMetaStateWithInfo <| withRef stx <| Term.withoutErrToSorry do
      commOfExpr (← Term.elabTerm stx none) stx tacticName

/-- Assign the instance arguments among the metavariables `ms` by type class synthesis. -/
private def synthInstances (ms : Array Expr) : MetaM Unit := do
  for m in ms do
    let m ← instantiateMVars m
    if let .mvar id := m then
      if (← isClass? (← inferType m)).isSome then
        id.assign (← synthInstance (← inferType m))

/-- A distribution or a sampler: the head `head` of a sample, and `comm?` when it is a sampler
`head`, which is applied to the continuation, with the commutation lemma `comm?`. -/
structure Pat where
  /-- The distribution, or the sampler. -/
  head : Expr
  /-- The commutation lemma of a sampler. -/
  comm? : Option Comm := none

/-- A step of a chain of samples: the distribution or sampler `head` and the continuation `cont`,
so that the chain is `head.bind cont`, or `head cont` for a sampler. -/
structure Sample extends Pat where
  /-- The rest of the chain, as a function of the sample. -/
  cont : Expr

/-- Recognize a custom sampler by a supplied commutation rule. -/
def samplerPat? (ctx : Context) (F : Expr) : MetaM (Option Pat) := do
  if ctx.comms.isEmpty then return none
  let some key := headKey? F | return none
  for c in ctx.comms do
    unless c.key == key && c.arity == F.getAppNumArgs do continue
    let ok ← withNewMCtxDepth do
      let (_, _, rhs, _) ← c.inst ctx.tacticName
      let .app F' _ := rhs | return false
      withReducible <| isDefEq F' F
    if ok then return some { head := F, comm? := some c }
  return none

/-- `e` as an application `F k` of a recognized sampler `F`. -/
private def customSample? (ctx : Context) (e : Expr) : MetaM (Option Sample) := do
  let .app F k := e.cleanupAnnotations | return none
  let some p ← samplerPat? ctx F | return none
  return some { p with cont := k }

/-- Read a sampling stage after its outer notation has been exposed. -/
private def parseSample? (ctx : Context) (e : Expr) : MetaM (Option Sample) := do
  match_expr e with
  | PMF.bind _ _ p f => return some { head := p, cont := f }
  | _ => customSample? ctx e

/-- The first sample of a chain, including a map or a bind exposed by head normalization.
Runs without building normalization proofs since callers only inspect the exposed head. -/
def sample? (ctx : Context) (e : Expr) : MetaM (Option Sample) := do
  let (head, _) ← normalizeBindHeadCore e (dropConstBind := ctx.dropConstBind) (needProof := false)
  parseSample? ctx head

/-- Run `k x b` with a new variable `x` for the argument of the function `f`, where `b` is `f x`
reduced. -/
def withBody {α : Type} (f : Expr) (k : Expr → Expr → MetaM α)
    (tacticName : String := "pmf_swap") : MetaM α := do
  let .forallE n dom _ _ ← whnf (← inferType f)
    | throwError "{tacticName}: expected a continuation, got{indentExpr f}"
  let n := if let .lam m .. := f then m else n
  withLocalDeclD n dom fun x => k x (f.beta #[x])

/-- The type of outcomes `α` of a distribution `p : PMF α`. -/
def outcomeType (p : Expr) (tacticName : String := "pmf_swap") : MetaM Expr := do
  let ty ← whnfR (← inferType p)
  let .app (.const ``PMF _) α := ty
    | throwError "{tacticName}: expected a distribution `PMF α`, got{indentExpr p}\n\
        of type{indentExpr ty}"
  return α

/-- The type of the samples of `p`: the outcomes of a distribution, or the argument of the
continuation of a sampler. -/
private def Pat.sampleType (p : Pat) (tacticName : String := "pmf_swap") : MetaM Expr := do
  if p.comm?.isNone then return ← outcomeType p.head tacticName
  let .forallE _ kTy _ _ ← whnf (← inferType p.head)
    | throwError "{tacticName}: internal error: a sampler is not a function"
  let .forallE _ α _ _ ← whnf kTy
    | throwError "{tacticName}: internal error: a continuation is not a function"
  return α

/-- The chain that samples `p` and continues with `k`. -/
private def Pat.front (p : Pat) (k : Expr) : MetaM Expr :=
  if p.comm?.isSome then return mkApp p.head k else mkPMFBindDirect p.head k

/-- `p.front f = p.front g` from `h : f = g`. -/
def stepCongr (p : Pat) (f h : Expr) : MetaM Expr := do
  if p.comm?.isNone then
    let fTy ← whnf (← inferType f)
    if let .forallE _ α body _ := fTy then
      if !body.hasLooseBVar 0 then
        let bodyWhnf ← whnfR body
        if bodyWhnf.isAppOfArity ``PMF 1 then
          if let some v := pmfLevel1? bodyWhnf then
            let pTy ← whnfR (← inferType p.head)
            if pTy.isAppOfArity ``PMF 1 then
              if let some u := pmfLevel1? pTy then
                let β := bodyWhnf.appArg!
                return ← mkCongrArg (mkApp3 (mkConst ``PMF.bind [u, v]) α β p.head) h
  let F ← withLocalDeclD `k (← inferType f) fun k => do mkLambdaFVars #[k] (← p.front k)
  mkCongrArg F h

/-- Whether `p` and `q` sample the same distribution, or the same sampler, up to reducible
unfolding. -/
private def sameHead (p q : Pat) : MetaM Bool := do
  if p.comm?.isSome != q.comm?.isSome then return false
  if p.head == q.head then return true
  withNewMCtxDepth <| withReducible <| isDefEq p.head q.head

/-- The depths at which the chain `e` samples `q`, up to reducible unfolding. A sample whose
distribution mentions an earlier sample is not equal to `q`, which is closed. The search for a
custom sampler stops at the first custom sampler unless the context supplies their commutation
rule. Heads are normalized as the search descends into the chain. -/
partial def findDepths (ctx : Context) (q : Pat) (e : Expr) (depth : Nat := 0) :
    MetaM (Array Nat) := do
  let some s ← sample? ctx e | return #[]
  let here ← sameHead s.toPat q
  if q.comm?.isSome && s.comm?.isSome && ctx.swapSamplers?.isNone then
    return if here then #[depth] else #[]
  let rest ← withBody s.cont (fun _ body => findDepths ctx q body (depth + 1)) ctx.tacticName
  return if here then #[depth] ++ rest else rest

/-- The first depth at which the chain `e` samples `q`, assigning the metavariables of `q`.
The same sampler boundaries as `findDepths` apply. -/
partial def firstDepth? (ctx : Context) (q : Pat) (e : Expr) (depth : Nat := 0) :
    MetaM (Option Nat) := do
  let some s ← sample? ctx e | return none
  if s.comm?.isSome == q.comm?.isSome then
    if s.head == q.head && !q.head.hasMVar then return some depth
    if ← withReducible <| isDefEq s.head q.head then return some depth
  if q.comm?.isSome && s.comm?.isSome && ctx.swapSamplers?.isNone then return none
  withBody s.cont (fun _ body => firstDepth? ctx q body (depth + 1)) ctx.tacticName

/-- A proof that the commutation lemma of `c` gives `lhs = rhs`. -/
private def commProof (ctx : Context) (c : Comm) (lhs rhs : Expr) : MetaM Expr := do
  let (pf, l, r, ms) ← c.inst ctx.tacticName
  unless ← isDefEq l lhs <&&> isDefEq r rhs do
    throwError "{ctx.tacticName}: {c.stx} does not prove{indentExpr (← mkEq lhs rhs)}"
  synthInstances ms
  let pf ← instantiateMVars pf
  if pf.hasExprMVar then
    throwError
      "{ctx.tacticName}: {c.stx} does not determine all of its arguments in{indentExpr lhs}"
  return pf

/-- A proof of `lhs = rhs`, where `lhs` samples `p` and then `q`, and `rhs` samples `q` and then
`p`, with the continuation `G` of both: `PMF.bind_comm` for two distributions, and the commutation
lemma for a sampler. -/
private def swapProof (ctx : Context) (p q : Pat) (G lhs rhs : Expr) : MetaM Expr :=
  match p.comm?, q.comm? with
  | none, none => do
    if lhs.isAppOfArity ``PMF.bind 4 then
      if let some (u, w) := pmfLevels2? lhs then
        let largs := lhs.getAppArgs
        if let .lam _ _ body _ := largs[3]!.cleanupAnnotations then
          let body := body.cleanupAnnotations
          if body.isAppOfArity ``PMF.bind 4 then
            if let some (v, _) := pmfLevels2? body then
              let bargs := body.getAppArgs
              if !bargs[0]!.hasLooseBVars then
                return mkApp6 (mkConst ``PMF.bind_comm [u, v, w])
                  largs[0]! bargs[0]! largs[1]! p.head q.head G
    mkAppM ``PMF.bind_comm #[p.head, q.head, G]
  | none, some c => commProof ctx c lhs rhs
  | some c, none => do mkEqSymm (← commProof ctx c rhs lhs)
  | some _, some _ => do
    let some swap := ctx.swapSamplers?
      | throwError "{ctx.tacticName}: no commutation rule for two custom samplers"
    swap p.head q.head G

/-- Move the sample at depth `k` of the chain `e`, which samples `q` independently of the earlier
samples, to the front. Normalize only the path to that sample, preserving the remaining
continuation. Returns `q.front g` and a proof of `e = q.front g`. -/
private partial def hoistAtCore (ctx : Context) (q : Pat) (e : Expr) (k : Nat) :
    MetaM (Expr × Option Expr) := do
  let (head, hNorm?) ← normalizeBindHeadCore e (dropConstBind := ctx.dropConstBind)
    (needProof := true)
  match k with
  | 0 => do
    let head := head.cleanupAnnotations
    let some s ← parseSample? ctx head
      | throwError "{ctx.tacticName}: internal error: no sample to move"
    if s.comm?.isSome == q.comm?.isSome && Expr.equal s.head q.head && head.isApp then
      return (head, hNorm?)
    let result ← q.front s.cont
    let hMove ← castEqProof head result (← mkEqRefl head)
    return (result, ← chainEqOpt e result hNorm? (some hMove))
  | k + 1 => do
    let some s ← parseSample? ctx head
      | throwError "{ctx.tacticName}: internal error: no sample to move"
    let p := s.toPat
    -- Inside the continuation, `fun x => q.front (G x)`.
    let (hcont?, G) ← withBody s.cont (fun x body => do
      let (inner, h?) ← hoistAtCore ctx q body k
      let h? ← match h? with
        | some h => pure (some (← mkLambdaFVars #[x] h))
        | none => pure none
      return (h?, ← mkLambdaFVars #[x] inner.appArg!)) ctx.tacticName
    let h₁? ← match hcont? with
      | some hcont => pure (some (← stepCongr p s.cont (← mkFunExt hcont)))
      | none => pure none
    let .forallE xName xTy _ _ ← whnf (← inferType s.cont)
      | throwError "{ctx.tacticName}: internal error: continuation is not a function"
    let xName := if let .lam m .. := s.cont then m else xName
    let yName ← withBody s.cont (fun x _ => do
      return if let .lam n .. := G.beta #[x] then n else `y) ctx.tacticName
    let lhs ← p.front (← withLocalDeclD xName xTy fun x => do
      mkLambdaFVars #[x] (← q.front (G.beta #[x])))
    let result ← q.front (← withLocalDeclD yName (← q.sampleType ctx.tacticName) fun y => do
      let pCont ← withLocalDeclD xName xTy fun x => do mkLambdaFVars #[x] (G.beta #[x, y])
      mkLambdaFVars #[y] (← p.front pCont))
    -- `p` then `q` is `q` then `p`.
    let h₂ ← swapProof ctx p q G lhs result
    let hMove ← match h₁? with
      | some h₁ => castEqProof head result (← mkEqTrans h₁ h₂)
      | none => castEqProof head result h₂
    return (result, ← chainEqOpt e result hNorm? (some hMove))

/-- Move the sample at depth `k` of the chain `e`, which samples `q` independently of the earlier
samples, to the front. Normalize only the path to that sample, preserving the remaining
continuation. Returns `q.front g` and a proof of `e = q.front g`. -/
def hoistAt (ctx : Context) (q : Pat) (e : Expr) (k : Nat) :
    MetaM (Expr × Expr) := do
  let (result, h?) ← hoistAtCore ctx q e k
  let proof ← match h? with
    | some h => pure h
    | none => castIfNeeded e result result result (← mkEqRefl result)
  return (result, proof)

end Cslib.Tactic.BindChain

end
