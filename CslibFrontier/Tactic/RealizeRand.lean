/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.RandomRules
public import CslibFrontier.Tactic.Realize

/-!
# `realize` for memory clients with private coins

This module extends `realize` to goals `RealizesRand B p input output safe time calls`, for a
client `p : δ → ProbOracleComp Memory.Op.Result α`. It walks the client syntax with the same
environment, word-encoding and live-word conventions as the deterministic engine
(`Cslib.Tactic.Realize`), and delegates every deterministic part to that engine:

* `OracleComp.liftRight m`: the deterministic engine certifies `m` (all its rules apply,
  including local `Realizes` certificates), and the certificate enters by `Realizes.toRand`.
  Its time is `memoryCost m s` plus its local work, and it makes no `rand` call.
* `pure a`: certified glue (`Realizes.toRandPure`), with time and calls zero.
* `coinWord n`: one `rand` instruction over a live word (`RealizesRand.coinWord₀`).
* `bind m f`: the continuation runs over the extended environment. Returned values and coins
  use specialized sequencing rules. For other clients, the continuation domain is required on
  supported outcomes and its grades are maximized by `pathMax`.
* Local `RealizesRand` certificates are reused through `RealizesRand.reindex`. Arguments that
  are not live words are staged once before the certified call.

## Design

The randomized judgment has two grades, a time and a `rand` budget, both uniform over all
paths, and its sequencing rule quantifies over the support of the first client's run. Its
certificates therefore do not fit the `Combinators` record, whose rules are stated for one
work grade and a sequencing at the interpreter's single run. Instead of a second copy of the
deterministic walk, this engine handles only the forms that involve coins or randomized
sequencing and hands every maximal deterministic sub-client to `Cslib.Tactic.Realize`, with the
same environment. The time grades are therefore deterministic `memoryCost` and work at the
leaves, combined by sums, `pathMax`, and `Finset.sup` over coin ranges. The coin
and constant cases simplify with `client_simps`
(`CslibFrontier.Computability.WordRAM.Realization.RandomCost`).

After composition, `realize` introduces `w d s hwords hmem hv h`: the width, the environment,
the memory, the input fits, memory well-formedness, the client's admissibility
(`DemonicValid`) and the goal's domain. Use `realize with name` to name the admissibility
hypothesis. It splits the generated domain into goals and leaves
the comparison of the generated time and `rand` budget with the requested ones (closed when
they agree definitionally, or by `omega`). Domain goals, `h` and the time and `rand` grades are
stated in the normal form `Cslib.Tactic.Realize.projNf` (named projections, `e.replicas` rather
than `e.2`), with the same `realize.*` options as the deterministic entry. Unlike there, the goal
closers are on by default (`randOption`): conditions about numerals only, conjuncts of the
requested domain `h` and support conditions `∀ a s', … → True` are closed; set
`realize.closeNumerals` or `realize.closeFromDomain` to `false` to keep them.

## Main definitions

* `Cslib.Tactic.RealizeRand.elabRealizeRand`: the elaborator for `RealizesRand` goals.
-/

public meta section

namespace Cslib.Tactic.RealizeRand

open Lean Meta Elab Tactic Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Tactic.Realize

/-- A goal closer of the randomized entry: on unless the option is explicitly set to `false`
(the deterministic entry keeps it off by default). -/
private def randOption (o : Lean.Option Bool) : CoreM Bool := do
  let opts ← getOptions
  return if opts.contains o.name then o.get opts || realize.tidy.get opts else true

/-- A randomized certificate built by `realize`. -/
private structure ROut where
  /-- A proof of `RealizesRand B prog input output safe time calls`. -/
  proof : Expr
  /-- The output encoding. -/
  output : Expr
  /-- The domain `fun w d s => …`. -/
  safe : Expr
  /-- The time grade `fun d s => …`. -/
  time : Expr
  /-- The `rand` budget `fun d s => …`. -/
  calls : Expr

/-- Read a certificate's output, domain and grades from its type, with beta-redexes and
projections of constructors reduced, and restate the proof at those forms. -/
private def readOut (proof : Expr) : MetaM ROut := do
  let ty ← whnfR (← instantiateMVars (← inferType proof))
  unless ty.isAppOfArity ``RealizesRand 11 do
    throwError "realize: internal error, expected a `RealizesRand` certificate{indentExpr ty}"
  let args := ty.getAppArgs
  let clean (e : Expr) : MetaM Expr := do reduceProjections (← Core.betaReduce e)
  let safe ← clean args[8]!
  let time ← clean args[9]!
  let calls ← clean args[10]!
  let proof ← mkExpectedTypeHint proof
    (mkAppN ty.getAppFn ((args.set! 8 safe).set! 9 time |>.set! 10 calls))
  return { proof, output := args[7]!, safe, time, calls }

/-- State `proof` for the client `prog` as written. The kernel checks the agreement. -/
private def certifyR (ctx : Ctx) (env : Env) (out : ROut) (prog : Expr) : MetaM ROut := do
  let proof ← mkExpectedTypeHint out.proof
    (← mkAppM ``RealizesRand #[ctx.basis, prog, env.input, out.output, out.safe, out.time,
      out.calls])
  return { out with proof }

/-- `Cslib.OracleComp.liftRight m`, with its deterministic client `m`. -/
private def liftRightArg? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``Cslib.OracleComp.liftRight 6 then some e.appArg! else none

/-- The bound `n` of a coin `Fin.val <$> ProbOracleComp.sample (ProbComp.unifFin n)`. -/
private def coinBound? (e : Expr) : MetaM (Option Expr) := do
  if e.isAppOfArity ``coinWord 1 then return some e.appArg!
  unless e.isAppOfArity ``Functor.map 6 do return none
  let f := e.getArg! 4
  let m ← whnfR (e.getArg! 5)
  unless f.getAppFn.isConstOf ``Fin.val || (← whnfR f).getAppFn.isConstOf ``Fin.val do
    return none
  unless m.isAppOfArity ``Cslib.ProbOracleComp.sample 4 do return none
  let q ← whnfR m.appArg!
  unless q.isAppOfArity ``Cslib.ProbComp.unifFin 1 do return none
  return some q.appArg!

/-- Whether the head is a form handled without unfolding. -/
private def isRandForm (e : Expr) : Bool :=
  (bindArgs? e).isSome || (pureArg? e).isSome || (liftRightArg? e).isSome

/-- The deterministic engine on `Realizes` goals of the same basis. -/
private def detCtx (ctx : Ctx) : Ctx := { ctx with comb := unboundedCombinators }

/-- The result type of a client with coins. -/
private def randResultType (body : Expr) : MetaM Expr := do
  let ty ← whnfR (← inferType body)
  unless ty.isAppOfArity ``PFunctor.FreeM 2 do
    throwError "realize: expected a client with coins, got{indentExpr body}"
  whnf ty.appArg!

/-- `pure a` as a deterministic client. -/
private def detPure (a : Expr) : MetaM Expr := do
  mkAppOptM ``Pure.pure #[mkConst ``Memory.Prog, none, ← inferType a, a]

mutual

/-- Certify a client `prog : δ → ProbOracleComp _ α` in the environment `env`. -/
private partial def realizeR (ctx : Ctx) (env : Env) (prog : Expr) (output? : Option Expr) :
    TermElabM ROut :=
  withLocalDeclD `d env.ty fun d => do
    let atoms := env.atoms.map (·.beta #[d])
    let mut body := (prog.beta #[d]).headBeta
    let mut out? : Option ROut := none
    for _ in [0:64] do
      if (bindArgs? body).isNone && (pureArg? body).isNone then
        if let some out ← tryRandCall ctx env d atoms body output? then
          out? := some out
          break
      if isRandForm body || (← coinBound? body).isSome then break
      if let some next ← unfoldDefinition? body then
        body := next.headBeta
      else
        let bodyR ← whnfR body
        if bodyR == body then break
        body := bodyR
    let out ← match out? with
      | some out => pure out
      | none => realizeBodyR ctx env d atoms body output?
    certifyR ctx env out prog

/-- Certify the body of a client for the environment variable `d`. -/
private partial def realizeBodyR (ctx : Ctx) (env : Env) (d : Expr) (atoms : Array Expr)
    (body : Expr) (output? : Option Expr) : TermElabM ROut := do
  -- a coin
  if let some n ← coinBound? body then
    if let some i ← findAtom atoms n then
      let proof ← mkAppOptM ``RealizesRand.coinWord₀
        #[ctx.basis, none, none, env.input, ← finLit env.k i]
      let out ← readOut proof
      if let some o := output? then
        unless ← isDefEq o out.output do
          throwError "realize: a coin returns one word; the requested encoding is{indentExpr o}"
      return out
    throwError "realize: the coin bound must be a live word{indentExpr n}"
  -- a lifted deterministic client
  if let some m := liftRightArg? body then
    let out ← realizeProg (detCtx ctx) env (← mkLambdaFVars #[d] m) output?
    unless ← isZeroWork env.ty out.work do
      throwError "realize: a lifted deterministic client requires a zero-work certificate"
    return ← readOut (← mkAppM ``Realizes.toRand₀ #[out.proof])
  -- a returned value
  if let some a := pureArg? body then
    let out ← realizeProg (detCtx ctx) env (← mkLambdaFVars #[d] (← detPure a)) output?
    unless ← isZeroWork env.ty out.work do
      throwError "realize: internal error, a returned value has local work"
    return ← readOut (← mkAppM ``Realizes.toRandPure #[out.proof])
  -- sequencing
  if let some (_, m, f) := bindArgs? body then
    return ← realizeBindR ctx env d m f output?
  throwError "realize: unsupported randomized client form{indentExpr body}\n\
    Expected a certified call, `bind`, `pure`, `OracleComp.liftRight`, or `coinWord`."

/-- Certify the staged client `rhs = pure a >>= f` and transport to `body = f a` by `pure_bind`
(`pureBindEq`), not by `rfl`: the kernel would compare them by unfolding the callee (R15). -/
private partial def realizeStagedR (ctx : Ctx) (env : Env) (d rhs body : Expr)
    (output? : Option Expr) : TermElabM ROut := do
  let out ← realizeR ctx env (← mkLambdaFVars #[d] rhs) output?
  let eq ← mkLambdaFVars #[d] (← pureBindEq rhs body)
  return { out with proof := ← mkAppM ``RealizesRand.congr #[out.proof, eq] }

/-- Certify `bind m f`: the first client, then the continuation over the extended
environment, by the rule matching the first client's form. -/
private partial def realizeBindR (ctx : Ctx) (env : Env) (d m f : Expr) (output? : Option Expr) :
    TermElabM ROut := do
  let α ← randResultType m
  let hP ← realizeR ctx env (← mkLambdaFVars #[d] m) none
  let l ← encodingWidth hP.output
  let env' ← extend env α hP.output l
  let fd ← mkLambdaFVars #[d] f
  let q ← withLocalDeclD `x env'.ty fun x => do
    let x1 ← mkAppM ``Prod.fst #[x]
    let x2 ← mkAppM ``Prod.snd #[x]
    mkLambdaFVars #[x] (fd.beta #[x1, x2]).headBeta
  let hQ ← realizeR ctx env' q output?
  let mR ← whnfR m
  let state := mkConst ``Memory.State
  let proof ← if let some a := pureArg? mR then do
      let (reply, next) ← withLocalDeclD `s state fun s => do
        return (← mkLambdaFVars #[d, s] a, ← mkLambdaFVars #[d, s] s)
      let hrun ← withLocalDeclD `w (mkConst ``Nat) fun w => withLocalDeclD `s state fun s => do
        let spec ← mkAppM ``Memory.spec #[w]
        let rand ← mkAppOptM ``StateTransitionSpec.toRandomized #[spec, none, none]
        let coins ← mkAppM ``RandomizedSpec.withCoins #[rand]
        mkLambdaFVars #[w, d, s] (← mkAppM ``RandomizedSpec.run_pure #[coins, a, s])
      mkAppM ``RealizesRand.bind_of_run #[hP.proof, hQ.proof, reply, next, hrun]
    else if (← coinBound? m).isSome || (← coinBound? mR).isSome then
      mkAppM ``RealizesRand.bind_coinWord #[hP.proof, hQ.proof]
    else
      mkAppM ``RealizesRand.bindMax #[hP.proof, hQ.proof]
  readOut (← mkAppM ``RealizesRand.drop_one #[(← readOut proof).proof])

/-- Reuse a local `RealizesRand` certificate before unfolding a call. Arguments that are not
live words are computed first, in the method's input encoding. -/
private partial def tryRandCall (ctx : Ctx) (env : Env) (d : Expr) (atoms : Array Expr)
    (body : Expr) (output? : Option Expr) : TermElabM (Option ROut) := do
  for (cert, args) in ← localCerts ``RealizesRand 11 ctx.basis do
    -- `matchMethodCall` reads the environment type at index 2 and the client at index 5
    let certArgs := #[args[2]!, args[3]!, args[0]!, args[1]!, args[4]!, args[5]!]
    let some arg ← tryBacktrack? (matchMethodCall certArgs body) | continue
    if let some o := output? then
      let some () ← tryBacktrack? (do
        return if ← isDefEq o args[7]! then some () else none) | continue
    let enc := args[6]!
    let kc ← encodingWidth enc
    let coords ← encodingAtoms enc arg kc
    let positions ← coords.mapM fun c => (findAtom atoms c : MetaM _)
    if positions.all Option.isSome then
      let positions := positions.map Option.get!
      let finEnv := mkApp (mkConst ``Fin) (mkNatLit env.k)
      let ix ← vecOf (← positions.toList.mapM fun i => (finLit env.k i : MetaM Expr)) finEnv
      let argClean ← etaContractStructures arg
      let f ← mkLambdaFVars #[d] argClean
      let finK := mkApp (mkConst ``Fin) (mkNatLit kc)
      let hwTy ← withLocalDeclD `e env.ty fun e => withLocalDeclD `i finK fun i => do
        let lhs := mkApp (← mkAppM ``DFunLike.coe #[enc, f.beta #[e]]) i
        let rhs := mkApp (← mkAppM ``DFunLike.coe #[env.input, e]) (mkApp ix i)
        mkForallFVars #[e, i] (← mkEq lhs rhs)
      let hw ← proveResult hwTy kc
      let proof ← mkAppM ``RealizesRand.reindex #[cert, f, env.input, ix, hw]
      return some (← readOut proof)
    -- compute the whole argument first, then call on the new live words
    let some out ← tryBacktrack? (do
      let argTy ← inferType arg
      let M := (← whnfR (← inferType body)).appFn!
      let staged ← withLocalDeclD `v argTy fun v => do
        let call := (mkApp args[5]! v).headBeta
        mkLambdaFVars #[v] call
      let pv ← mkAppOptM ``Pure.pure #[M, none, none, arg]
      let rhs ← mkAppM ``Bind.bind #[pv, staged]
      return some (← realizeStagedR ctx env d rhs body output?)) | continue
    return some out
  return none

end

/-- Prove a goal `RealizesRand B p input output safe time calls`, leaving the generated domain
and the comparison of grades in the entry context. -/
def elabRealizeRand (historyName? : Option Name) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← whnfR (← goal.getType))
  unless target.isAppOfArity ``RealizesRand 11 do
    throwError "realize: the goal is not a `RealizesRand` certificate:{indentExpr target}"
  let args := target.getAppArgs
  let δ := args[0]!
  let B := args[4]!
  let p := args[5]!
  let input := args[6]!
  let output := args[7]!
  let k ← encodingWidth input
  let exact ← withNewMCtxDepth (isDefEq B (mkConst ``Cslib.WordRAM.Basis.exact))
  let standard ← withNewMCtxDepth (isDefEq B (mkConst ``Cslib.WordRAM.Basis.standard))
  let atoms ← withLocalDeclD `d δ fun d => do
    (← encodingAtoms input d k).mapM (mkLambdaFVars #[d] ·)
  let env : Env := { ty := δ, k, input, atoms }
  let ctx : Ctx := { comb := unboundedCombinators, basis := B, exact, standard }
  let out ← Term.withSynthesize <| realizeR ctx env p (some output)
  let proof ← instantiateMVars out.proof
  let g ← goal.assert `hcert (← inferType proof) proof
  let (_, g) ← g.intro1P
  setGoals [g]
  let hcert := mkIdent `hcert
  evalTactic (← `(tactic|
    refine Cslib.WordRAM.Realization.RealizesRand.consequence_valid (h := $hcert) ?_))
  evalTactic (← `(tactic| clear $hcert:ident))
  let [g] ← getGoals | throwError "realize: internal error in `consequence`"
  let (_, g) ← g.introN 7 [`w, `d, `s, `hwords, `hmem, historyName?.getD `hv, `h]
  -- the goal and the domain `h` in the normal form `projNf`, as in the deterministic entry
  let named ← realizeOption realize.namedProjections
  let norm (e : Expr) : MetaM Expr := do
    if named then projNf e else Core.betaReduce e
  let g ← g.withContext do
    let g ← g.replaceTargetDefEq (← norm (← g.getType))
    let hdecl := (← getLCtx).lastDecl.get!
    g.replaceLocalDeclDefEq hdecl.fvarId (← norm hdecl.type)
  setGoals [g]
  evalTactic (← `(tactic| refine ⟨?_, ?_, ?_⟩))
  let [gs, gt, gc] ← getGoals | throwError "realize: internal error splitting the obligations"
  setGoals [gs]
  evalTactic (← `(tactic| try simp only [true_and, and_true, and_self, Nat.add_zero]))
  -- the same presentation as the deterministic entry: conditions common to both branches of an
  -- `if` once, named projections, and conditions closed by numerals or by the domain `h`
  let hoist ← realizeOption realize.hoistBranchGoals
  let domain ← (← getGoals).flatMapM fun g => liftMetaM (splitDomain g hoist)
  let domain ← domain.mapM fun g => g.withContext do
    g.replaceTargetDefEq (← norm (← g.getType))
  -- with `realize.closeNumerals`, a support-quantified condition `∀ a s', … → True` (a
  -- continuation without a domain) is closed
  let closeTrivial ← randOption realize.closeNumerals
  let domain ← domain.filterM fun g => g.withContext do
    let t ← instantiateMVars (← g.getType)
    if closeTrivial && t.isForall && t.getForallBody.isConstOf ``True then
      let pf ← forallTelescope t fun xs _ => mkLambdaFVars xs (mkConst ``True.intro)
      g.assign pf
      return false
    return true
  let fromDomain ← randOption realize.closeFromDomain
  let domain ← domain.filterM fun g => do
    -- (a nested `←` would run the closers unconditionally)
    if closeTrivial then if ← liftMetaM (closeNumeral g) then return false
    if fromDomain then if ← liftMetaM (closeFromDomain g) then return false
    return true
  let kept ← dedupDomainGoals domain
  let mut grades : Array MVarId := #[]
  for g in [gt, gc] do
    -- grades with named projections too (`e.replicas`, not `e.2`)
    let g ← g.withContext do g.replaceTargetDefEq (← norm (← g.getType))
    setGoals [g]
    evalTactic (← `(tactic| try simp only [Nat.zero_add, Nat.add_zero, pathMax_const,
      Finset.sup_bot, finset_sup_range_succ_const]))
    evalTactic (← `(tactic| try first | exact le_rfl | exact Nat.zero_le _ | omega))
    grades := grades ++ (← getGoals).toArray
  setGoals (kept.toList ++ grades.toList)

end Cslib.Tactic.RealizeRand

namespace Cslib.WordRAM

open Lean Elab Tactic in
/-- Extend `realize` to `RealizesRand` goals (`Cslib.Tactic.RealizeRand.elabRealizeRand`). -/
elab_rules : tactic | `(tactic| realize $[with $hv:ident]?) => withMainContext do
  let target ← instantiateMVars (← Meta.whnfR (← (← getMainGoal).getType))
  unless target.isAppOfArity ``Cslib.WordRAM.Realization.RealizesRand 11 do
    throwUnsupportedSyntax
  Cslib.Tactic.RealizeRand.elabRealizeRand (hv.map (·.getId))

end Cslib.WordRAM
