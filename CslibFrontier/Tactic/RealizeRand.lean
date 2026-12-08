/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.RandomLoop
public import CslibFrontier.Computability.WordRAM.Realization.RandomRules
public import CslibFrontier.Computability.WordRAM.Realization.RandomValid
public import CslibFrontier.Tactic.Realize
public import CslibFrontier.Computability.WordRAM.Realization.ProgFrame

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
* `coinWord n`, that is `Fin.val <$> ProbOracleComp.sample (ProbComp.unifFin n)`: one `rand`
  instruction (`RealizesRand.coinWord₀`), time zero (absorbed) and one call. A bound `n` that is
  not a live word is first computed by certified glue.
* `bind m f`: the continuation runs over the environment extended by the encoded answer.
  After a lifted deterministic client or a returned value the answer and memory are passed in
  closed form, as in the deterministic engine (`RealizesRand.bind_of_run`); after a coin the
  continuation is required at every `i ≤ n` and its grades are maximized over
  `Finset.range (n + 1)` (`RealizesRand.bind_coinWord`); after any other randomized client the
  continuation's domain is quantified over the support of the first client's run and its grades
  are maximized by `pathMax` (`RealizesRand.bindMax`). The bind's control unit is absorbed.
* `f <$> m`: certified as `m >>= fun a => pure (f a)`.
* `if` on a word comparison: `RealizesRand.branch`, located and staged as in the deterministic
  engine. Only the selected alternative's domain and grades are retained.
* a call of a method with a local `RealizesRand` certificate, on live words:
  `RealizesRand.reindex`. Arguments that are not live words are computed first; the staged
  call is restated as the call by `pure_bind`, not by `rfl`, so that the kernel never unfolds
  the method to compare them.
* `randIterate step D n a`: `RealizesRand.iterateMax`, after computing the initial state and the
  fuel; the body runs over the whole environment and the loop state, and the domain (the body's
  domain at every state reached before the cutoff) and grades (`iterationMax`) are stated for the
  client's own loop `randIterate step D`. `randWhile G step D n a` is the iteration of its guarded
  body for the whole cutoff (`randWhile_eq_randIterate`), so its time counts the cutoff.
* `realize … using I` proves the reached-state domain of a `randIterate` loop from an invariant
  `I j b s'` indexed by the iterations done (`forall_reached_of_inv`, R1).
* A recursive client with the iteration equations is first restated as `randIterate` with
  `realize [...] rewriting [h]`, `h` its equation with `randIterate` (proved by induction).

## Design

The randomized judgment has two grades, a time and a `rand` budget, both uniform over all
paths, and its sequencing rule quantifies over the support of the first client's run. Its
certificates therefore do not fit the `Combinators` record, whose rules are stated for one
work grade and a sequencing at the interpreter's single run. Instead of a second copy of the
deterministic walk, this engine handles only the forms that involve coins or randomized
sequencing and hands every maximal deterministic sub-client to `Cslib.Tactic.Realize`, with the
same environment. The time grades are therefore deterministic `memoryCost` and work at the
leaves, combined by sums, `pathMax`, `Finset.sup` over coin ranges, `if`, and
`iterationMax` for loops; they unfold by `simp` with `client_simps`
(`CslibFrontier.Computability.WordRAM.Realization.RandomCost`).

After composition, `realize` introduces `w d s hwords hmem hv h`: the width, the environment,
the memory, the input fits, memory well-formedness, the client's admissibility
(`DemonicValid`) and the goal's domain. It splits the generated domain into goals and leaves
the comparison of the generated time and `rand` budget with the requested ones (closed when
they agree definitionally, or by `omega`). Domain goals, `h` and the time and `rand` grades are
stated in the normal form `Cslib.Tactic.Realize.projNf` (named projections, `e.replicas` rather
than `e.2`), with the same `realize.*` options as the deterministic entry. Unlike there, the goal
closers are on by default (`randOption`): conditions about numerals only, conjuncts of the
requested domain `h` and support conditions `∀ a s', … → True` are closed; set
`realize.closeNumerals` or `realize.closeFromDomain` to `false` to keep them.

## Main definitions

* `Cslib.Tactic.RealizeRand.elabRealizeRand`: the elaborator for `RealizesRand` goals.
* `Cslib.Tactic.RealizeRand.randOption`: the goal closers' options, on unless set to `false`.
-/

public meta section

namespace Cslib.Tactic.RealizeRand

open Lean Meta Elab Tactic Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Tactic.Realize

/-- A call `m C[if c then a else b]` whose argument selects by an `if`, possibly inside a
definition (R12), as `if c then m C[a] else m C[b]`, with the proof that this equals the call. -/
private def liftArgumentIte? (d body : Expr) : MetaM (Option (Expr × Expr)) := do
  unless body.isApp do return none
  let arg ← unfoldSelections d body.appArg!
  let some choice := arg.find? fun e => e.isAppOfArity ``ite 5 && !e.hasLooseBVars
    | return none
  let call := mkApp body.appFn! arg
  let f ← withLocalDeclD `selected (← inferType choice) fun x => do
    mkLambdaFVars #[x] ((← kabstract call choice).instantiate1 x)
  let proof ← mkAppOptM ``apply_ite #[none, none, f, choice.getArg! 1,
    choice.getArg! 2, choice.getArg! 3, choice.getArg! 4]
  let some (_, _, rhs) := (← inferType proof).eq? | return none
  let rhs := rhs.headBeta
  let rhs ← if rhs.isAppOfArity ``ite 5 then
      pure (mkAppN rhs.getAppFn (rhs.getAppArgs.modify 3 (·.headBeta) |>.modify 4 (·.headBeta)))
    else pure rhs
  let eq ← mkExpectedTypeHint (← mkEqSymm proof) (← mkEq rhs body)
  return some (rhs, eq)

/-- A goal closer of the randomized entry: on unless the option is explicitly set to `false`
(the deterministic entry keeps it off by default). -/
def randOption (o : Lean.Option Bool) : CoreM Bool := do
  let opts ← getOptions
  return if opts.contains o.name then o.get opts || realize.tidy.get opts else true

/-- A randomized certificate built by `realize`. -/
structure ROut where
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
def readOut (proof : Expr) : MetaM ROut := do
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
def certifyR (ctx : Ctx) (env : Env) (out : ROut) (prog : Expr) : MetaM ROut := do
  let proof ← mkExpectedTypeHint out.proof
    (← mkAppM ``RealizesRand #[ctx.basis, prog, env.input, out.output, out.safe, out.time,
      out.calls])
  return { out with proof }

/-- `Cslib.OracleComp.liftRight m`, with its deterministic client `m`. -/
def liftRightArg? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``Cslib.OracleComp.liftRight 6 then some e.appArg! else none

/-- The bound `n` of a coin `Fin.val <$> ProbOracleComp.sample (ProbComp.unifFin n)`. -/
def coinBound? (e : Expr) : MetaM (Option Expr) := do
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
def isRandForm (e : Expr) : Bool :=
  (bindArgs? e).isSome || (pureArg? e).isSome || isClientMap e || e.isAppOfArity ``ite 5 ||
  (liftRightArg? e).isSome || e.isAppOfArity ``randIterate 6 || e.isAppOfArity ``randWhile 8

/-- The deterministic engine on `Realizes` goals of the same basis. -/
def detCtx (ctx : Ctx) : Ctx := { ctx with comb := unboundedCombinators }

/-- The result type of a client with coins. -/
def randResultType (body : Expr) : MetaM Expr := do
  let ty ← whnfR (← inferType body)
  unless ty.isAppOfArity ``PFunctor.FreeM 2 do
    throwError "realize: expected a client with coins, got{indentExpr body}"
  whnf ty.appArg!

/-- Collect local `RealizesRand` certificates in the active basis. -/
def localRandCerts (ctx : Ctx) : MetaM (Array (Expr × Array Expr)) := do
  let mut out := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars decl.type)
    unless ty.isAppOfArity ``RealizesRand 11 do continue
    let args := ty.getAppArgs
    if ← withNewMCtxDepth (withReducible (isDefEq args[4]! ctx.basis)) then
      out := out.push (decl.toExpr, args)
  return out

/-- `pure a` as a deterministic client. -/
def detPure (a : Expr) : MetaM Expr := do
  mkAppOptM ``Pure.pure #[mkConst ``Memory.Prog, none, ← inferType a, a]

mutual

/-- Certify a client `prog : δ → ProbOracleComp _ α` in the environment `env`. -/
partial def realizeR (ctx : Ctx) (env : Env) (prog : Expr) (output? : Option Expr) :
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
partial def realizeBodyR (ctx : Ctx) (env : Env) (d : Expr) (atoms : Array Expr)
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
    -- compute the bound first: `coinWord n = pure n >>= coinWord`
    let staged ← withLocalDeclD `r (mkConst ``Nat) fun r => do
      mkLambdaFVars #[r] (← mkAppM ``coinWord #[r])
    let pn ← mkAppOptM ``Pure.pure #[(← inferType body).appFn!, none, none, n]
    let rhs ← mkAppM ``Bind.bind #[pn, staged]
    return ← realizeStagedR ctx env d rhs body output?
  -- a lifted deterministic client
  if let some m := liftRightArg? body then
    let out ← realizeProg (detCtx ctx) env (← mkLambdaFVars #[d] m) output?
    let proof ← if ← isZeroWork env.ty out.work then mkAppM ``Realizes.toRand₀ #[out.proof]
      else mkAppM ``Realizes.toRand #[out.proof]
    return ← readOut proof
  -- a returned value
  if let some a := pureArg? body then
    let out ← realizeProg (detCtx ctx) env (← mkLambdaFVars #[d] (← detPure a)) output?
    unless ← isZeroWork env.ty out.work do
      throwError "realize: internal error, a returned value has local work"
    return ← readOut (← mkAppM ``Realizes.toRandPure #[out.proof])
  -- sequencing
  if let some (_, m, f) := bindArgs? body then
    return ← realizeBindR ctx env d m f output?
  -- a result map
  if isClientMap body then
    let f := body.appFn!.appArg!
    let m := body.appArg!
    let eq ← mkAppM ``bind_pure_comp #[f, m]
    let some (_, rhs, _) := (← inferType eq).eq?
      | throwError "realize: internal error expanding a result map"
    let some (_, m', f') := bindArgs? rhs
      | throwError "realize: internal error expanding a result map"
    let out ← realizeBindR ctx env d m' f' output?
    let proof ← mkAppM ``RealizesRand.congr #[out.proof, ← mkLambdaFVars #[d] eq]
    return { out with proof }
  -- branching
  if body.isAppOfArity ``ite 5 then
    return ← realizeIteR ctx env d atoms body output?
  -- loops
  if body.isAppOfArity ``randWhile 8 then
    let args := body.getAppArgs
    let eq ← mkAppOptM ``randWhile_eq_randIterate
      #[args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, args[6]!, args[7]!]
    let some (_, _, rhs) := (← inferType eq).eq? | throwError "realize: internal error"
    let out ← realizeIterateR ctx env d atoms rhs output?
    let proof ← mkAppM ``RealizesRand.congr #[out.proof, ← mkLambdaFVars #[d] (← mkEqSymm eq)]
    return { out with proof }
  if body.isAppOfArity ``randIterate 6 then
    return ← realizeIterateR ctx env d atoms body output?
  throwError "realize: unsupported randomized client form{indentExpr body}\n\
    Expected `bind`, `map`, `pure`, `OracleComp.liftRight` of a memory client, a coin\n\
    `coinWord n`, `if` on a word comparison, `randIterate` or `randWhile`."

/-- Certify the staged client `rhs = pure a >>= f` and transport to `body = f a` by `pure_bind`
(`pureBindEq`), not by `rfl`: the kernel would compare them by unfolding the callee (R15). -/
partial def realizeStagedR (ctx : Ctx) (env : Env) (d rhs body : Expr) (output? : Option Expr) :
    TermElabM ROut := do
  let out ← realizeR ctx env (← mkLambdaFVars #[d] rhs) output?
  let eq ← mkLambdaFVars #[d] (← pureBindEq rhs body)
  return { out with proof := ← mkAppM ``RealizesRand.congr #[out.proof, eq] }

/-- Certify `bind m f`: the first client, then the continuation over the extended
environment, by the rule matching the first client's form. -/
partial def realizeBindR (ctx : Ctx) (env : Env) (d m f : Expr) (output? : Option Expr) :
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
  let proof ← if let some m₀ := liftRightArg? mR then do
      let (reply, next) ← withLocalDeclD `s state fun s => do
        let (r, s') ← replyState m₀ s
        return (← mkLambdaFVars #[d, s] r, ← mkLambdaFVars #[d, s] s')
      let hrun ← withLocalDeclD `w (mkConst ``Nat) fun w => withLocalDeclD `s state fun s => do
        let h ← mkAppM ``run_liftRight_eq #[w, m₀, s]
        let some (_, lhs, _) := (← inferType h).eq? | throwError "realize: internal error"
        let pair ← mkAppM ``Prod.mk #[reply.beta #[d, s], next.beta #[d, s]]
        let rhs ← mkAppOptM ``PMF.pure #[none, pair]
        mkLambdaFVars #[w, d, s] (← mkExpectedTypeHint h (← mkEq lhs rhs))
      mkAppM ``RealizesRand.bind_of_run #[hP.proof, hQ.proof, reply, next, hrun]
    else if let some a := pureArg? mR then do
      let (reply, next) ← withLocalDeclD `s state fun s => do
        return (← mkLambdaFVars #[d, s] a, ← mkLambdaFVars #[d, s] s)
      let hrun ← withLocalDeclD `w (mkConst ``Nat) fun w => withLocalDeclD `s state fun s => do
        mkLambdaFVars #[w, d, s] (← mkAppOptM ``run_pure_eq #[none, w, a, s])
      mkAppM ``RealizesRand.bind_of_run #[hP.proof, hQ.proof, reply, next, hrun]
    else if (← coinBound? m).isSome || (← coinBound? mR).isSome then
      mkAppM ``RealizesRand.bind_coinWord #[hP.proof, hQ.proof]
    else
      mkAppM ``RealizesRand.bindMax #[hP.proof, hQ.proof]
  readOut (← mkAppM ``RealizesRand.drop_one #[(← readOut proof).proof])

/-- Certify `if c then t else e` on a word comparison of live words. -/
partial def realizeIteR (ctx : Ctx) (env : Env) (d : Expr) (atoms : Array Expr) (body : Expr)
    (output? : Option Expr) : TermElabM ROut := do
  if (← cond? (body.getArg! 1)).isNone then
    if let some normalized ← normalizeBranch? body then
      let out ← realizeBodyR ctx env d atoms normalized.expr output?
      let eq ← mkLambdaFVars #[d] (← mkEqSymm (← normalized.getProof))
      return { out with proof := ← mkAppM ``RealizesRand.congr #[out.proof, eq] }
  let c := body.getArg! 1
  let inst := body.getArg! 2
  let t := body.getArg! 3
  let e := body.getArg! 4
  let (kind, a, b) ← parseCond c
  let ia? ← findAtom atoms a
  let ib? ← findAtom atoms b
  let (some ia, some ib) := (ia?, ib?) | do
    -- compute the operand that is not live first
    let x := if ia?.isNone then a else b
    let rebuilt ← withLocalDeclD `r (mkConst ``Nat) fun r => do
      let c' ← if ia?.isNone then rebuildCond c r b else rebuildCond c a r
      mkLambdaFVars #[r] (← mkAppM ``ite #[c', t, e])
    let M := (← whnfR (← inferType body)).appFn!
    let pn ← mkAppOptM ``Pure.pure #[M, none, none, x]
    let rhs ← mkAppM ``Bind.bind #[pn, rebuilt]
    let out ← realizeR ctx env (← mkLambdaFVars #[d] rhs) output?
    let canonical := (rebuilt.beta #[x]).headBeta
    let hc ← mkExpectedTypeHint (← mkEqRefl c) (← mkEq (canonical.getArg! 1) c)
    let eq ← mkAppOptM ``ite_cond_congr
      #[body.getArg! 0, canonical.getArg! 1, c, canonical.getArg! 2, inst, t, e, hc]
    let eq ← mkEqTrans (← pureBindEq rhs canonical) eq
    let proof ← mkAppM ``RealizesRand.congr #[out.proof, ← mkLambdaFVars #[d] eq]
    return { out with proof }
  let out ← match output? with
    | some o => pure o
    | none => encodingOf (← randResultType body)
  let k := env.k
  let hp ← realizeR ctx env (← mkLambdaFVars #[d] t) (some out)
  let hn ← realizeR ctx env (← mkLambdaFVars #[d] e) (some out)
  let cond ← mkAppM kind #[← finLit k ia, ← finLit k ib]
  let nativeCond ← mkAppM ``test #[cond, ← mkAppM ``DFunLike.coe #[env.input, d]]
  let nativeInst ← synthInstance (← mkAppM ``Decidable #[nativeCond])
  let hc ← mkExpectedTypeHint (← mkEqRefl c) (← mkEq nativeCond c)
  let condCongr (α pos neg : Expr) : MetaM Expr :=
    mkAppOptM ``ite_cond_congr #[α, nativeCond, c, nativeInst, inst, pos, neg, hc]
  let proof ← mkAppM ``RealizesRand.branch #[cond, hp.proof, hn.proof]
  let proof ← mkAppM ``RealizesRand.congr
    #[proof, ← mkLambdaFVars #[d] (← condCongr (body.getArg! 0) t e)]
  let nat := mkConst ``Nat
  let state := mkConst ``Memory.State
  let prop := mkSort Level.zero
  let grade (pos neg : Expr) (idx : Nat) (proof : Expr) : MetaM Expr := do
    let eq ← withLocalDeclD `s state fun s => do
      mkFunextN #[d, s] (← condCongr nat (pos.beta #[d, s]) (neg.beta #[d, s]))
    transportField proof eq idx
  let proof ← grade hp.time hn.time 9 proof
  let proof ← grade hp.calls hn.calls 10 proof
  let safeEq ← withLocalDeclD `w nat fun w => withLocalDeclD `s state fun s => do
    mkFunextN #[w, d, s] (← condCongr prop (hp.safe.beta #[w, d, s]) (hn.safe.beta #[w, d, s]))
  readOut (← transportField proof safeEq 8)

/-- Certify `randIterate step D n a`: compute the initial state and the fuel, then run the body
over the whole environment and the loop state (`RealizesRand.iterateMax`). -/
partial def realizeIterateR (ctx : Ctx) (env : Env) (d : Expr) (_atoms : Array Expr)
    (body : Expr) (output? : Option Expr) : TermElabM ROut := do
  unless ctx.exact do throwError "realize: randomized loops are certified in the exact basis"
  let args := body.getAppArgs
  let (σ, step, D, n, a) := (args[1]!, args[2]!, args[3]!, args[4]!, args[5]!)
  let out ← match output? with
    | some o => pure o
    | none => encodingOf σ
  let l ← encodingWidth out
  let envB ← extend env σ out l
  let simple := D == d && !step.containsFVar d.fvarId!
  let Dfun ← mkLambdaFVars #[d] D
  let bodyE ← if simple then pure step else
    withLocalDeclD `x envB.ty fun x => do
      let x1 ← mkAppM ``Prod.fst #[x]
      let x2 ← mkAppM ``Prod.snd #[x]
      mkLambdaFVars #[x] (mkApp (step.replaceFVar d x1) (← mkAppM ``Prod.mk #[Dfun.beta #[x1], x2]))
  let hB ← realizeR ctx envB bodyE (some out)
  let hbody ← withLocalDeclD `e env.ty fun e => withLocalDeclD `a σ fun x => do
    let lhs := mkApp bodyE (← mkAppM ``Prod.mk #[e, x])
    let rhs := mkApp step (← mkAppM ``Prod.mk #[Dfun.beta #[e], x])
    mkLambdaFVars #[e, x] (← mkExpectedTypeHint (← mkEqRefl lhs) (← mkEq lhs rhs))
  let hLoop ← mkAppOptM ``RealizesRand.iterateMax
    #[none, none, none, none, none, env.input, out, bodyE, step, Dfun, hbody, none, none, none,
      hB.proof]
  let word ← encodingOf (mkConst ``Nat)
  let ty ← whnfR (← inferType body)
  let M := ty.appFn!
  let mkPure (v : Expr) : MetaM Expr := mkAppOptM ``Pure.pure #[M, none, none, v]
  -- the fuel after the initial state, then the loop
  let h2 ← withLocalDeclD `x envB.ty fun x => do
    let nx := (← mkLambdaFVars #[d] n).beta #[← mkAppM ``Prod.fst #[x]]
    let hN ← realizeR ctx envB (← mkLambdaFVars #[x] (← mkPure nx)) (some word)
    let reply ← withLocalDeclD `s (mkConst ``Memory.State) fun s => mkLambdaFVars #[x, s] nx
    let next ← withLocalDeclD `s (mkConst ``Memory.State) fun s => mkLambdaFVars #[x, s] s
    let hrun ← withLocalDeclD `w (mkConst ``Nat) fun w =>
      withLocalDeclD `s (mkConst ``Memory.State) fun s => do
        mkLambdaFVars #[w, x, s] (← mkAppOptM ``run_pure_eq #[none, w, nx, s])
    let h ← mkAppM ``RealizesRand.bind_of_run #[hN.proof, hLoop, reply, next, hrun]
    mkAppM ``RealizesRand.drop_one #[(← readOut h).proof]
  let hA ← realizeR ctx env (← mkLambdaFVars #[d] (← mkPure a)) (some out)
  let reply ← withLocalDeclD `s (mkConst ``Memory.State) fun s => mkLambdaFVars #[d, s] a
  let next ← withLocalDeclD `s (mkConst ``Memory.State) fun s => mkLambdaFVars #[d, s] s
  let hrun ← withLocalDeclD `w (mkConst ``Nat) fun w =>
    withLocalDeclD `s (mkConst ``Memory.State) fun s => do
      mkLambdaFVars #[w, d, s] (← mkAppOptM ``run_pure_eq #[none, w, a, s])
  let h ← mkAppM ``RealizesRand.bind_of_run #[hA.proof, h2, reply, next, hrun]
  let h ← mkAppM ``RealizesRand.drop_one #[(← readOut h).proof]
  -- the client's loop
  let prog := (← instantiateMVars (← inferType h)).getArg! 5
  let eq ← mkExpectedTypeHint (← mkEqRefl body) (← mkEq (mkApp prog d) body)
  readOut (← mkAppM ``RealizesRand.congr #[h, ← mkLambdaFVars #[d] eq])

/-- Reuse a local `RealizesRand` certificate before unfolding a call. Arguments that are not
live words are computed first, in the method's input encoding. -/
partial def tryRandCall (ctx : Ctx) (env : Env) (d : Expr) (atoms : Array Expr) (body : Expr)
    (output? : Option Expr) : TermElabM (Option ROut) := do
  for (cert, args) in ← localRandCerts ctx do
    -- `matchMethodCall` reads the environment type at index 2 and the client at index 5
    let certArgs := #[args[2]!, args[3]!, args[0]!, args[1]!, args[4]!, args[5]!]
    let some arg ← tryBacktrack? (matchMethodCall certArgs body) | continue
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
      let out ← readOut proof
      if let some o := output? then
        unless ← isDefEq o out.output do continue
      return some out
    -- an argument selected by an `if`, possibly inside a definition (R12): one call per branch
    if let some (rhs, eq) ← liftArgumentIte? d body then
      let out ← realizeR ctx env (← mkLambdaFVars #[d] rhs) output?
      let eq ← mkLambdaFVars #[d] eq
      return some { out with proof := ← mkAppM ``RealizesRand.congr #[out.proof, eq] }
    -- compute the whole argument first, then call on the new live words
    let argTy ← inferType arg
    let M := (← whnfR (← inferType body)).appFn!
    let staged ← withLocalDeclD `v argTy fun v => do
      let call := (mkApp args[5]! v).headBeta
      mkLambdaFVars #[v] call
    let pv ← mkAppOptM ``Pure.pure #[M, none, none, arg]
    let rhs ← mkAppM ``Bind.bind #[pv, staged]
    return some (← realizeStagedR ctx env d rhs body output?)
  return none

end

/-- Prove a goal `RealizesRand B p input output safe time calls`, leaving the generated domain
and the comparison of grades in the entry context. -/
def elabRealizeRand : TacticM Unit := withMainContext do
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
  let (_, g) ← g.introN 7 [`w, `d, `s, `hwords, `hmem, `hv, `h]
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
  -- named projections are always on here, as in the first version of this entry
  let domain ← domain.mapM fun g => g.withContext do
    g.replaceTargetDefEq (← projNf (← g.getType))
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
  -- A condition repeated in the same local context is proved once. Only in the same context: a
  -- proof in another branch may use that branch's hypothesis (a kernel error on free variables).
  let mut kept : Array MVarId := #[]
  for g in domain do
    let t ← instantiateMVars (← g.getType)
    let lctx := (← g.getDecl).lctx
    let dup? ← kept.findM? fun g' => do
      return (← g'.getDecl).lctx.getFVarIds == lctx.getFVarIds &&
        (← instantiateMVars (← g'.getType)) == t
    match dup? with
    | some g' => g.assign (mkMVar g')
    | none => kept := kept.push g
  let mut grades : Array MVarId := #[]
  for g in [gt, gc] do
    -- grades with named projections too (`e.replicas`, not `e.2`)
    let g ← g.withContext do g.replaceTargetDefEq (← norm (← g.getType))
    setGoals [g]
    evalTactic (← `(tactic| try simp only [Nat.zero_add, Nat.add_zero, pathMax_const,
      finset_sup_zero, finset_sup_range_succ_const, ite_self, mul_iterationMax_const,
      mul_iterationMax_const_add_one]))
    evalTactic (← `(tactic| try first | exact le_rfl | exact Nat.zero_le _ | omega))
    grades := grades ++ (← getGoals).toArray
  setGoals (kept.toList ++ grades.toList)

end Cslib.Tactic.RealizeRand

namespace Cslib.WordRAM

open Lean Elab Tactic in
/-- Extend `realize` to `RealizesRand` goals (`Cslib.Tactic.RealizeRand.elabRealizeRand`). -/
elab_rules : tactic | `(tactic| realize $[with $_hv:ident]?) => withMainContext do
  let target ← instantiateMVars (← Meta.whnfR (← (← getMainGoal).getType))
  unless target.isAppOfArity ``Cslib.WordRAM.Realization.RealizesRand 11 do
    throwUnsupportedSyntax
  Cslib.Tactic.RealizeRand.elabRealizeRand

end Cslib.WordRAM
