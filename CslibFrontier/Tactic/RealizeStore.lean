/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.Realize

/-!
# `realize` for zero-work multi-port store clients

This module extends `realize` to zero-work goals
`Store.Realizes σ B p input output safe (fun _ _ => 0)` for a capability-indexed multi-port client
`p : δ → Store.Prog σ α`, as a standalone extension layered atop `CslibFrontier/Tactic/Realize.lean`
and `CslibFrontier/Computability/WordRAM/Realization/BoundedTactic.lean`. It reuses the environment,
word-encoding, live-word, and goal-presentation machinery of `Cslib.Tactic.Realize`, delegating
pure glue and single-port flat programs to `realizeProg` with `RealizesBounded` combinators:

* `pure a`: certified via `realizeProg` and lifted port-freely by `Store.Realizes.of_pure_bounded`.
* `Store.onPort t ht m`: certified via `realizeProg` (zero local work) and lifted onto static
  writable port `t` by `Store.Realizes.of_realizesBounded`.
* `Store.weaken hσ p`: recurses at the narrower static signature `σ₁` and applies
  `Store.Realizes.weaken`.
* `Store.read`, `Store.write`, `Store.grow`, `Store.shrink`, `Store.width`: lowered to the
  corresponding single-instruction `Store.Realizes` rules on static ports, staging non-live word
  operands with `pure`.
* `bind m f`: sequences with `Store.Realizes.bind₀_of_run` at closed-form replies and next stores
  for `pure` and primitive store operations, keeping the first stage's result type un-unfolded so
  `WordEncoding` instances and local method matching stay intact.
* `if c then t else e`: lowers native word-comparison guards (`=`, `<`, `>`, reusing `cond?` and
  `rebuildCond`), stages non-live operands, and applies `Store.Realizes.branch₀`.
* Local zero-work `Store.Realizes` certificates (including `Store.Realizes.growBy` and
  `Store.Realizes.shrinkBy`, and certificates lifted along local `Basis.Simulates` witnesses via
  `Store.Realizes.mapSimulates`): reused via `Store.Realizes.reindex` when every encoded argument
  coordinate is already a live word.

Like `Cslib.Tactic.RealizeRand`, `realize.closeNumerals` and `realize.closeFromDomain` default to
`true` unless explicitly disabled. Note that `realize ... rewriting [...]` is not supported on
`Store.Realizes` goals: its macro in `CslibFrontier/Tactic/Realize.lean` runs `conv => arg 2`,
which targets `B` instead of `p`. All definitions are original library infrastructure.

## Main definitions

* `Cslib.Tactic.RealizeStore.elabRealizeStore`: elaborator for zero-work `Store.Realizes` goals.
* `Cslib.WordRAM.evalRealizeStore`: `no_fallback` `realize` tactic extension dispatching
  `Store.Realizes` goals to `elabRealizeStore` and declining other targets.
-/

public meta section

namespace Cslib.Tactic.RealizeStore

open Lean Meta Elab Tactic Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.Tactic.Realize

/-- Combinator bundle for frontier-bounded `RealizesBounded` subgoals. -/
private def boundedCombinators : Combinators where
  label := "RealizesBounded"
  cert := ``RealizesBounded
  consequenceWork := ``RealizesBounded.consequence_work
  consequenceValid := ``RealizesBounded.consequence_valid
  congr := ``RealizesBounded.congr
  reindex := ``RealizesBounded.reindex
  monoMul := ``RealizesBounded.mono_mul
  mapSimulates := ``RealizesBounded.mapSimulates
  pure0 := ``RealizesBounded.pure₀
  bind0OfRun := ``RealizesBounded.bind₀_of_run
  bind := ``RealizesBounded.bind
  read := ``RealizesBounded.read
  write := ``RealizesBounded.write
  alloc := ``RealizesBounded.alloc
  allocDirty := ``RealizesBounded.allocDirty
  branch0 := ``RealizesBounded.branch₀
  branch := ``RealizesBounded.branch
  iterate0 := ``RealizesBounded.iterate₀
  iterateRuntime := ``RealizesBounded.iterateRuntime
  iterate0Sim := ``RealizesBounded.iterate₀_of_simulates
  iterateRuntimeSim := ``RealizesBounded.iterateRuntime_of_simulates
  while0 := ``RealizesBounded.while₀
  whileBounded := ``RealizesBounded.whileBounded

/-- Goal-closer option defaulting to `true` unless explicitly set to `false`. -/
private def storeOption (o : Lean.Option Bool) : CoreM Bool := do
  let opts ← getOptions
  return if opts.contains o.name then o.get opts || realize.tidy.get opts else true

/-- Active store-realization context: deterministic engine context and port-signature parameters. -/
private structure SCtx where
  det : Ctx
  ι : Expr
  dec : Expr
  σ : Expr
  storeTy : Expr

/-- A zero-work `Store.Realizes` certificate produced by `realizeS`. -/
private structure SOut where
  proof : Expr
  resTy : Expr
  output : Expr
  safe : Expr

private def zeroStoreWork (δ storeTy : Expr) : MetaM Expr :=
  withLocalDeclD `d δ fun d => withLocalDeclD `s storeTy fun s =>
    mkLambdaFVars #[d, s] (mkNatLit 0)

private def isZeroStoreWork (δ storeTy work : Expr) : MetaM Bool := do
  withNewMCtxDepth <| withReducible <| isDefEq work (← zeroStoreWork δ storeTy)

private def readOut (sctx : SCtx) (proof : Expr) : MetaM SOut := do
  let ty ← whnfR (← instantiateMVars (← inferType proof))
  unless ty.isAppOfArity ``Store.Realizes 13 do
    throwError "realize: internal error, expected a `Store.Realizes` certificate{indentExpr ty}"
  let args := ty.getAppArgs
  let safe ← reduceProjections (← Core.betaReduce args[11]!)
  let work ← zeroStoreWork args[4]! sctx.storeTy
  let proof ← mkExpectedTypeHint proof
    (mkAppN ty.getAppFn ((args.set! 11 safe).set! 12 work))
  return { proof, resTy := args[5]!, output := args[10]!, safe }

private def certifyS (sctx : SCtx) (env : Env) (out : SOut) (prog : Expr) : MetaM SOut := do
  let work ← zeroStoreWork env.ty sctx.storeTy
  let ty ← mkAppOptM ``Store.Realizes
    #[sctx.ι, sctx.dec, mkNatLit env.k, none, env.ty, out.resTy,
      sctx.σ, sctx.det.basis, prog, env.input, out.output, out.safe, work]
  return { out with proof := ← mkExpectedTypeHint out.proof ty }

private def isStoreForm (e : Expr) : Bool :=
  (bindArgs? e).isSome || (pureArg? e).isSome ||
  e.isAppOfArity ``PFunctor.FreeM.lift 2 || e.isAppOfArity ``ite 5 ||
  e.isAppOfArity ``Store.onPort 6 || e.isAppOfArity ``Store.weaken 6

private def detPure (a : Expr) : MetaM Expr := do
  mkAppOptM ``Pure.pure #[mkConst ``Memory.Prog, none, ← inferType a, a]

private def bindPureS (sctx : SCtx) (a cont : Expr) : MetaM Expr := do
  let prog ← mkAppOptM ``Store.Prog #[sctx.ι, sctx.σ]
  let pa ← mkAppOptM ``Pure.pure #[prog, none, ← inferType a, a]
  mkAppOptM ``Bind.bind #[prog, none, none, none, pa, cont]

private def contractStagedS (proof : Expr) : MetaM Expr := do
  let ty ← instantiateMVars (← inferType proof)
  let p := ty.getArg! 8
  let .forallE _ δ _ _ ← whnf (← inferType p) | return proof
  withLocalDeclD `d δ fun d => do
    let lhs ← Core.betaReduce (p.beta #[d])
    let some (_, m, f) := bindArgs? lhs | return proof
    let some a := pureArg? m | return proof
    let rhs ← Core.betaReduce (f.beta #[a])
    let eq ← mkLambdaFVars #[d] (← pureBindEq lhs rhs)
    mkAppM ``Store.Realizes.congr #[proof, eq]

private def storeReplyState (sctx : SCtx) (m s : Expr) : MetaM (Expr × Expr) := do
  let m' ← whnfR m
  if let some a := pureArg? m' then return (a, s)
  let nat := mkConst ``Nat
  if m'.isAppOfArity ``PFunctor.FreeM.lift 2 then
    let op ← whnfR m'.appArg!
    let oa := op.getAppArgs
    if oa.size ≥ 3 then
      let t := oa[2]!
      let st := mkApp s t
      let upd (opt : Expr) : MetaM Expr := do
        let bank ← mkAppM ``Option.getD #[opt, st]
        mkAppOptM ``Function.update #[sctx.ι, none, sctx.dec, s, t, bank]
      match op.getAppFn.constName? with
      | some ``Store.Op.read =>
        return (mkApp (← mkAppM ``Cslib.WordRAM.AddressSpace.mem #[st]) oa[3]!, s)
      | some ``Store.Op.write =>
        return (mkConst ``Unit.unit,
          ← upd (← mkAppM ``Cslib.WordRAM.AddressSpace.write? #[st, oa[4]!, oa[5]!]))
      | some ``Store.Op.grow =>
        return (← mkAppM ``Cslib.WordRAM.AddressSpace.frontier #[st],
          ← upd (← mkAppM ``Cslib.WordRAM.AddressSpace.push? #[st, ← mkNumeral nat 0]))
      | some ``Store.Op.shrink =>
        return (mkConst ``Unit.unit,
          ← upd (← mkAppM ``Cslib.WordRAM.AddressSpace.pop? #[st]))
      | some ``Store.Op.width =>
        return (← mkAppM ``Cslib.WordRAM.AddressSpace.width #[st], s)
      | _ => pure ()
  let spec ← mkAppOptM ``Store.spec #[sctx.ι, sctx.dec, sctx.σ, ← mkNumeral nat 0]
  return (← mkAppM ``StateTransitionSpec.clientResult #[spec, s, m],
    ← mkAppM ``StateTransitionSpec.clientState #[spec, s, m])

private def localStoreCerts (sctx : SCtx) : MetaM (Array (Expr × Array Expr)) := do
  let eqR (a b : Expr) : MetaM Bool := withNewMCtxDepth (withReducible (isDefEq a b))
  let mut direct := #[]
  let mut lifted := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars decl.type)
    unless ty.isAppOfArity ``Store.Realizes 13 do continue
    let args := ty.getAppArgs
    unless ← eqR args[0]! sctx.ι do continue
    unless ← eqR args[6]! sctx.σ do continue
    unless ← isZeroStoreWork args[4]! sctx.storeTy args[12]! do continue
    if ← eqR args[7]! sctx.det.basis then
      direct := direct.push (decl.toExpr, args)
    else
      for (srcB, φ) in sctx.det.sims do
        if ← eqR args[7]! srcB then
          if let some pf ← tryBacktrack? (do
              return some (← mkAppM ``Store.Realizes.mapSimulates #[decl.toExpr, φ])) then
            lifted := lifted.push (pf, args.set! 7 sctx.det.basis)
            break
  return direct ++ lifted

private def tryStoreCall (sctx : SCtx) (env : Env) (d : Expr) (atoms : Array Expr)
    (body : Expr) (output? : Option Expr) : TermElabM (Option SOut) := do
  for (cert, args) in ← localStoreCerts sctx do
    if let some out ← tryBacktrack? (do
      let some arg ← matchMethodCall args[4]! args[8]! body | return none
      if let some o := output? then
        unless ← isDefEq o args[10]! do return none
      let enc := args[9]!
      let k ← encodingWidth enc
      let coords ← encodingAtoms enc arg k
      let positions ← coords.mapM fun c => (findAtom atoms c : MetaM _)
      unless positions.all Option.isSome do return none
      let arg ← etaContractStructures arg
      let proof ← wireCall ``Store.Realizes.reindex env d arg cert enc
        (positions.map Option.get!)
      return some (← readOut sctx proof)) then
      return some out
  return none

mutual

private partial def realizeS (sctx : SCtx) (env : Env) (prog : Expr) (output? : Option Expr) :
    TermElabM SOut :=
  withLocalDeclD `d env.ty fun d => do
    let atoms := env.atoms.map (·.beta #[d])
    let stepLoop : TermElabM SOut := do
      let mut body := (prog.beta #[d]).headBeta
      for _ in [0:64] do
        if !isPrimitiveClientForm body then
          if let some out ← tryStoreCall sctx env d atoms body output? then
            return out
        let bodyR ← whnfR body
        if bodyR != body && !isPrimitiveClientForm bodyR then
          if let some out ← tryStoreCall sctx env d atoms bodyR output? then
            return out
        if isStoreForm bodyR then
          return ← realizeBodyS sctx env d atoms bodyR output?
        if let some next ← unfoldDefinition? bodyR then
          body := next.headBeta
        else
          return ← realizeBodyS sctx env d atoms bodyR output?
      realizeBodyS sctx env d atoms (← whnfR body) output?
    let out ← stepLoop
    certifyS sctx env out prog

private partial def realizeQueryS (sctx : SCtx) (env : Env) (d : Expr) (atoms : Array Expr)
    (body : Expr) (output? : Option Expr) : TermElabM SOut := do
  let op ← whnfR body.appArg!
  let oa := op.getAppArgs
  let (rule, hasCap, wordIdxs) ← match op.getAppFn.constName? with
    | some ``Store.Op.read => pure (``Store.Realizes.read, false, #[3])
    | some ``Store.Op.write => pure (``Store.Realizes.write, true, #[4, 5])
    | some ``Store.Op.grow => pure (``Store.Realizes.grow, true, #[])
    | some ``Store.Op.shrink => pure (``Store.Realizes.shrink, true, #[])
    | some ``Store.Op.width => pure (``Store.Realizes.width, false, #[])
    | _ => throwError "realize: unsupported store operation{indentExpr op}"
  let t := oa[2]!
  if t.containsFVar d.fvarId! || (hasCap && oa[3]!.containsFVar d.fvarId!) then
    throwError "realize: store port must be static, independent of the input{indentExpr t}"
  for j in wordIdxs do
    if (← findAtom atoms oa[j]!).isNone then
      let rebuilt ← withLocalDeclD `r (mkConst ``Nat) fun r => do
        mkLambdaFVars #[r] (mkApp2 (mkConst ``PFunctor.FreeM.lift
          body.getAppFn.constLevels!) (body.getArg! 0) (mkAppN op.getAppFn (oa.set! j r)))
      return ← realizeBodyS sctx env d atoms (← bindPureS sctx oa[j]! rebuilt) output?
  let idx ← wordIdxs.mapM fun j => do
    let some i ← findAtom atoms oa[j]! | throwError "realize: internal error"
    finLit env.k i
  let base : Array (Option Expr) :=
    #[sctx.ι, sctx.dec, sctx.σ, sctx.det.basis, mkNatLit env.k, env.ty, env.input, t]
  let cap : Array (Option Expr) := if hasCap then #[some oa[3]!] else #[]
  let proof ← mkAppOptM rule (base ++ cap ++ idx.map some)
  let out ← readOut sctx proof
  if let some o := output? then
    unless ← isDefEq out.output o do
      throwError "realize: the store operation returns encoding{indentExpr out.output}\n\
        but the goal requires{indentExpr o}"
  return out

private partial def realizeBindS (sctx : SCtx) (env : Env) (d m f : Expr)
    (output? : Option Expr) : TermElabM SOut := do
  let hP ← realizeS sctx env (← mkLambdaFVars #[d] m) none
  let (env', q) ← bindContinuation env d f hP.resTy hP.output
  let hQ ← realizeS sctx env' q output?
  let (reply, next) ← withLocalDeclD `s sctx.storeTy fun s => do
    let (r, s') ← storeReplyState sctx m s
    return (← mkLambdaFVars #[d, s] r, ← mkLambdaFVars #[d, s] s')
  let refl (g : Expr) : MetaM Expr :=
    lambdaBoundedTelescope g 2 fun xs b => do mkLambdaFVars xs (← mkEqRefl b)
  let proof ← mkAppM ``Store.Realizes.bind₀_of_run
    #[hP.proof, hQ.proof, reply, next, ← refl reply, ← refl next]
  readOut sctx proof

private partial def realizeBranchS (sctx : SCtx) (env : Env) (d : Expr) (atoms : Array Expr)
    (body : Expr) (output? : Option Expr) : TermElabM SOut := do
  let c := body.getArg! 1
  let inst := body.getArg! 2
  let t := body.getArg! 3
  let e := body.getArg! 4
  let some (kind, a, b) ← cond? c
    | throwError "realize: expected a word comparison (`=`, `<`, or `>`), got{indentExpr c}"
  let ia? ← findAtom atoms a
  let ib? ← findAtom atoms b
  let (some ia, some ib) := (ia?, ib?) | do
    let x := if ia?.isNone then a else b
    let rebuilt ← withLocalDeclD `r (mkConst ``Nat) fun r => do
      let c' ← if ia?.isNone then rebuildCond c r b else rebuildCond c a r
      mkLambdaFVars #[r] (← mkAppM ``ite #[c', t, e])
    let out ← realizeBodyS sctx env d atoms (← bindPureS sctx x rebuilt) output?
    let canonical := (rebuilt.beta #[x]).headBeta
    let hc ← mkExpectedTypeHint (← mkEqRefl c) (← mkEq (canonical.getArg! 1) c)
    let eq ← mkLambdaFVars #[d] (← mkAppOptM ``ite_cond_congr
      #[body.getArg! 0, canonical.getArg! 1, c, canonical.getArg! 2, inst, t, e, hc])
    let proof ← contractStagedS out.proof
    return { out with proof := ← mkAppM ``Store.Realizes.congr #[proof, eq] }
  let resTy := (← whnfR (← inferType body)).appArg!
  let out ← output?.getDM (encodingOf resTy)
  let hp ← realizeS sctx env (← mkLambdaFVars #[d] t) (some out)
  let hn ← realizeS sctx env (← mkLambdaFVars #[d] e) (some out)
  let cond ← mkAppM kind #[← finLit env.k ia, ← finLit env.k ib]
  let nativeCond ← mkAppM ``test #[cond, ← mkAppM ``DFunLike.coe #[env.input, d]]
  let nativeInst ← synthInstance (← mkAppM ``Decidable #[nativeCond])
  let hc ← mkExpectedTypeHint (← mkEqRefl c) (← mkEq nativeCond c)
  let condCongr (α pos neg : Expr) : MetaM Expr :=
    mkAppOptM ``ite_cond_congr #[α, nativeCond, c, nativeInst, inst, pos, neg, hc]
  let proof ← mkAppM ``Store.Realizes.branch₀ #[cond, hp.proof, hn.proof]
  let eq ← mkLambdaFVars #[d] (← condCongr (body.getArg! 0) t e)
  let proof ← mkAppM ``Store.Realizes.congr #[proof, eq]
  let safe ← withLocalDeclD `w (mkConst ``Nat) fun w =>
    withLocalDeclD `s sctx.storeTy fun s => do
      mkLambdaFVars #[w, d, s] (mkApp5 (mkConst ``ite [Level.one]) (mkSort Level.zero) c inst
        (hp.safe.beta #[w, d, s]) (hn.safe.beta #[w, d, s]))
  let safeEq ← withLocalDeclD `w (mkConst ``Nat) fun w =>
    withLocalDeclD `s sctx.storeTy fun s => do
      mkFunextN #[w, d, s]
        (← condCongr (mkSort Level.zero) (hp.safe.beta #[w, d, s]) (hn.safe.beta #[w, d, s]))
  let proof ← transportField proof safeEq 11
  return { proof, resTy := hp.resTy, output := out, safe }

private partial def realizeBodyS (sctx : SCtx) (env : Env) (d : Expr) (atoms : Array Expr)
    (body : Expr) (output? : Option Expr) : TermElabM SOut := do
  if let some (_, m, f) := bindArgs? body then
    return ← realizeBindS sctx env d m f output?
  if let some a := pureArg? body then
    let out ← realizeProg sctx.det env (← mkLambdaFVars #[d] (← detPure a)) output?
    unless ← isZeroWork env.ty out.work do
      throwError "realize: internal error, a returned value has local work"
    let f ← mkLambdaFVars #[d] a
    let proof ← mkAppOptM ``Store.Realizes.of_pure_bounded
      #[sctx.ι, sctx.dec, sctx.σ, sctx.det.basis, mkNatLit env.k, none, env.ty, none,
        f, env.input, out.output, out.safe, out.work, out.proof]
    return ← readOut sctx proof
  if body.isAppOfArity ``PFunctor.FreeM.lift 2 then
    return ← realizeQueryS sctx env d atoms body output?
  if body.isAppOfArity ``ite 5 then
    return ← realizeBranchS sctx env d atoms body output?
  if body.isAppOfArity ``Store.onPort 6 then
    let α := body.getArg! 2
    let t := body.getArg! 3
    let ht := body.getArg! 4
    let m := body.getArg! 5
    if t.containsFVar d.fvarId! || ht.containsFVar d.fvarId! then
      throwError "realize: `Store.onPort` port must be static{indentExpr t}"
    let pm ← mkLambdaFVars #[d] m
    let out ← realizeProg sctx.det env pm output?
    unless ← isZeroWork env.ty out.work do
      throwError "realize: `Store.onPort` requires a zero-work `RealizesBounded` certificate"
    let proof ← mkAppOptM ``Store.Realizes.of_realizesBounded
      #[sctx.ι, sctx.dec, sctx.σ, sctx.det.basis, mkNatLit env.k, none, env.ty, α,
        pm, env.input, out.output, out.safe, out.work, t, ht, out.proof]
    return ← readOut sctx proof
  if body.isAppOfArity ``Store.weaken 6 then
    let σ₁ := body.getArg! 1
    let hσ := body.getArg! 4
    let p := body.getArg! 5
    if σ₁.containsFVar d.fvarId! || hσ.containsFVar d.fvarId! then
      throwError "realize: `Store.weaken` signature must be static{indentExpr σ₁}"
    let out ← realizeS { sctx with σ := σ₁ } env (← mkLambdaFVars #[d] p) output?
    return ← readOut sctx (← mkAppM ``Store.Realizes.weaken #[hσ, out.proof])
  throwError "realize: unsupported store client form{indentExpr body}\n\
    Expected a certified live-word call, `bind`, `pure`, a store primitive, `if`,\n\
    `Store.onPort`, or `Store.weaken`."

end

/-- Prove a zero-work goal `Store.Realizes σ B p input output safe (fun _ _ => 0)`, leaving the
generated domain obligations in the entry context (`w d s hwords hmem h`, plus the named valid
history when invoked as `realize with <name>`). -/
def elabRealizeStore (historyName? : Option Name := none) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← whnfR (← goal.getType))
  unless target.isAppOfArity ``Store.Realizes 13 do
    throwError "realize: the goal is not a `Store.Realizes` certificate:{indentExpr target}"
  let args := target.getAppArgs
  let ι := args[0]!
  let dec := args[1]!
  let δ := args[4]!
  let σ := args[6]!
  let B := args[7]!
  let p := args[8]!
  let input := args[9]!
  let output := args[10]!
  let storeTy ← mkAppM ``AddressSpaceStore #[ι]
  unless ← isZeroStoreWork δ storeTy args[12]! do
    throwError "realize: `Store.Realizes` requires zero local work, got{indentExpr args[12]!}"
  let (env, det) ← mkInitialEnvCtx boundedCombinators δ B input
  let sctx : SCtx := { det, ι, dec, σ, storeTy }
  let out ← Term.withSynthesize <| realizeS sctx env p (some output)
  let proof ← instantiateMVars out.proof
  let safe ← instantiateMVars out.safe
  let work ← zeroStoreWork δ storeTy
  let cons ← mkAppOptM ``Store.Realizes.consequence_valid
    #[ι, dec, σ, B, args[2]!, args[3]!, δ, args[5]!, p, input, output,
      safe, work, args[11]!, proof]
  let [hsafe] ← goal.apply cons | throwError "realize: internal error in `consequence_valid`"
  let g ← entryGoal hsafe historyName?
  setGoals [g]
  evalTactic (← `(tactic| try simp only [true_and, and_true, and_self, Nat.add_zero]))
  let hoist ← realizeOption realize.hoistBranchGoals
  let closeTrivial ← storeOption realize.closeNumerals
  let fromDomain ← storeOption realize.closeFromDomain
  let kept ← finishDomainGoals hoist closeTrivial fromDomain (normalizeTargets := true)
  setGoals kept.toList

end Cslib.Tactic.RealizeStore

namespace Cslib.WordRAM

open Lean Elab Tactic in
/-- Extend `realize` to zero-work `Store.Realizes` goals
(`Cslib.Tactic.RealizeStore.elabRealizeStore`). -/
@[tactic Cslib.WordRAM.tacticRealizeWith_, no_fallback]
def evalRealizeStore : Tactic
  | `(tactic| realize $[with $hv:ident]?) => withMainContext do
    let target ← instantiateMVars (← Meta.whnfR (← (← getMainGoal).getType))
    unless target.isAppOfArity ``Cslib.DataStructure.WordRAM.AddressSpace.Store.Realizes 13 do
      throwUnsupportedSyntax
    Cslib.Tactic.RealizeStore.elabRealizeStore (hv.map (·.getId))
  | _ => throwUnsupportedSyntax

end Cslib.WordRAM

end
