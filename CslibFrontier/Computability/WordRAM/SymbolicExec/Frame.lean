/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.RegisterFrame
public import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Register facts across calls

A proof about a word-RAM program that calls subprograms carries the registers it still needs across
each call: the specification of a call gives its result state `y` and a *frame*, a statement
`∀ i, i ≠ r → … → y.regs i = x.regs i` of the registers the call leaves alone, and the proof needs
`y.regs a = v` for every register `a` the next call reads. Written by hand, each such fact names the
frames it passes, proves each of their premises at `a`, and names the hypothesis that gives the
value: `(cf _ (by decide) (by decide)).trans ((bf _ (by decide)).trans ha)`.

`regs_frame` proves these facts from the hypotheses, without naming them, including across renamed
register banks (`Data.comap`, `Data.extend`) and framed calls (`Data.havoc`). `wram_exec *` and
`wram_simp *` use the same context scanner to supply register, frame, and memory-equality rewrites
automatically during symbolic execution.

## Main definitions

* `regs_frame`: prove an equation between register reads and values, a conjunction or `Prop`-valued
  structure of such equations, or a frame, by following each read `y.regs a` back through the
  frames, bank views, and `Data.havoc` layers among the hypotheses to a hypothesis that states the
  value.
* `wram_exec *`, `wram_simp *`: symbolic execution and read simplification automatically resolving
  register equations, frames, bank views, and `y.mem = x.mem` chains from the local context.
-/

public section

namespace Cslib.WordRAM

namespace RegsFrame

open Lean Meta Elab Tactic

/-- A register frame: a proof of a statement `∀ xs, s'.regs i = s.regs i` with `i` among `xs`. -/
meta structure Frame where
  /-- The proof. -/
  proof : Expr
  /-- Its statement. -/
  type : Expr
  /-- How error messages name the frame. -/
  name : MessageData

/-- The facts about registers and whole-memory / cell equalities among the hypotheses. -/
meta structure Facts where
  /-- The frames, by their later state `s'`. -/
  frames : Std.HashMap Expr (Array Frame) := {}
  /-- The values: `(s, a) ↦ (v, h)` for `h : s.regs a = v` (or `f a = v` for `f : Fin r → ℕ`). -/
  values : Std.HashMap (Expr × Expr) (Expr × Expr) := {}
  /-- Memory equalities: `s' ↦ (s, h)` for `h : s'.mem = s.mem`. -/
  memEqs : Std.HashMap Expr (Expr × Expr) := {}
  /-- Memory cell values: `(s, a) ↦ (v, h)` for `h : s.mem a = v`. -/
  memValues : Std.HashMap (Expr × Expr) (Expr × Expr) := {}

/-- Per-invocation memoization cache for register keys, discharged premises, and resolved reads. -/
private meta structure EvalCache where
  baseLCtx : LocalContext
  regKeys : Std.HashMap (Expr × Expr) Expr := {}
  disch : Std.HashMap Expr (Option Expr × Bool) := {}
  resolved : Std.HashMap Expr (Option (Expr × Option Expr)) := {}

/-- Whether every free variable in `e` is bound in `lctx`. -/
private meta def fvarsIn (lctx : LocalContext) (e : Expr) : Bool :=
  !e.hasFVar || (e.find? fun t => match t with | .fvar fv => !lctx.contains fv | _ => false).isNone

/-- Create a fresh `EvalCache` anchored at the current local context. -/
private meta def mkEvalCache : MetaM (IO.Ref EvalCache) := do
  IO.mkRef { baseLCtx := ← getLCtx }

/-- The parts `(r, s, i)` of a read `s.regs i` of a register of `s : Data r`. -/
meta def read? (e : Expr) : Option (Expr × Expr × Expr) :=
  if e.isAppOfArity ``Data.regs 3 then some (e.getArg! 0, e.getArg! 1, e.getArg! 2) else none

/-- The parts `(r, v, i)` of a bare register-bank function read `v i` (`v : Fin r → ℕ` local fvar),
such as `v` introduced by `wram_call … framed with v m post`. Rejects non-function local variables
via a direct `LCtx` lookup before calling `inferType` or `whnfR`. -/
private meta def finFnRead? (e : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let .app v i := e.cleanupAnnotations | return none
  let .fvar fv := v | return none
  let some decl := (← getLCtx).find? fv | return none
  if let .forallE _ dom cod _ := decl.type.cleanupAnnotations then
    if !cod.hasLooseBVars then
      let domC := dom.cleanupAnnotations
      let codC := cod.cleanupAnnotations
      if codC.isConstOf ``Nat then
        if domC.isAppOfArity ``Fin 1 then
          return some (domC.appArg!, v, i)
        if domC.isConstOf ``Nat || domC.isConstOf ``Int || domC.isConstOf ``Bool then
          return none
      else if let some codName := codC.getAppFn.constName? then
        unless ← isReducible codName do return none
  unless (← inferType e).isConstOf ``Nat do return none
  let_expr Fin r := ← whnfR (← inferType i) | return none
  return some (r, v, i)

/-- Whether `F.values` records any bare `Fin r → ℕ` local function read. -/
private meta def hasFinFnValues (F : Facts) : MetaM Bool := do
  let lctx ← getLCtx
  for ((s, _), _) in F.values do
    if let .fvar fv := s then
      if let some d := lctx.find? fv then
        let tyC := d.type.cleanupAnnotations
        if !tyC.isAppOfArity ``Data 1 && !(← whnfR tyC).isAppOfArity ``Data 1 then
          return true
  return false

/-- The parts `(r, s, a)` of a memory read `s.mem a` of `s : Data r`. -/
private meta def memRead? (e : Expr) : Option (Expr × Expr × Expr) :=
  if e.isAppOfArity ``Data.mem 3 then some (e.getArg! 0, e.getArg! 1, e.getArg! 2) else none

/-- The parts `(r, s)` of a whole-memory projection `s.mem`. -/
private meta def memProj? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``Data.mem 2 then some (e.getArg! 0, e.getArg! 1) else none

/-- Extract a `ℕ` literal directly from `.lit (.natVal k)` or canonical `OfNat.ofNat Nat k`. -/
private meta def fastNatLit? (e : Expr) : Option ℕ :=
  match e.cleanupAnnotations with
  | .lit (.natVal k) => some k
  | e =>
    if e.isAppOfArity ``OfNat.ofNat 3 &&
        (e.getArg! 0).cleanupAnnotations.isConstOf ``Nat &&
        (e.getArg! 2).cleanupAnnotations.isAppOf ``instOfNatNat then
      match (e.getArg! 1).cleanupAnnotations with
      | .lit (.natVal k) => some k
      | _ => none
    else
      none

/-- Fast structural extraction of a concrete `Fin r` register value without `whnfD`, falling back
to `WP.Exec.regValue?` for general expressions. -/
private meta def fastRegValue? (r i : Expr) : MetaM (Option ℕ) := do
  let i ← instantiateMVars i
  if i.hasFVar || i.hasMVar then return none
  let env ← getEnv
  let mut cur := i.cleanupAnnotations
  for _ in [:4] do
    if cur.isAppOfArity ``Fin.mk 3 then
      if let some k := fastNatLit? (cur.getArg! 1) then
        return some k
      break
    else if cur.isAppOfArity ``OfNat.ofNat 3 then
      if (cur.getArg! 2).cleanupAnnotations.isAppOf ``Fin.instOfNat then
        if let (some k, some rv) := (fastNatLit? (cur.getArg! 1), fastNatLit? r) then
          if rv > 0 then
            return some (k % rv)
      break
    else if let .const c [] := cur then
      match env.find? c with
      | some (.defnInfo info) => cur := info.value.cleanupAnnotations
      | _ => break
    else
      break
  WP.Exec.regValue? r i

/-- Extract a concrete `ℕ` value from a literal or `Fin.val r i` without `whnfD`. -/
private meta def fastNatVal? (e : Expr) : MetaM (Option ℕ) := do
  let ec := e.cleanupAnnotations
  if let some k := fastNatLit? ec then return some k
  if ec.isAppOfArity ``Fin.val 2 then
    return ← fastRegValue? (ec.getArg! 0) (ec.getArg! 1)
  return none

/-- The key of the register name `i : Fin r`: its value if it evaluates to a literal, so that
`Reg.levels` and `(3 : Fin 64)` are the same register, and otherwise the name itself. -/
meta def regKey (r i : Expr) : MetaM Expr := do
  match ← fastRegValue? r i with
  | some k => return mkRawNatLit k
  | none => instantiateMVars i

/-- Cached `regKey` lookup avoiding repeated `WP.Exec.regValue?` reductions for a register. -/
private meta def regKeyCached (cache? : Option (IO.Ref EvalCache)) (r i : Expr) : MetaM Expr := do
  if let some ref := cache? then
    let k := (r, i)
    if let some v := (← ref.get).regKeys[k]? then
      return v
    let v ← regKey r i
    ref.modify fun c => { c with regKeys := c.regKeys.insert k v }
    return v
  regKey r i

/-- The frame `J.regs_eq he` of an execution hypothesis `he : J …`, such as `ExecWithin w c x y T`,
when the lemma `J.regs_eq` exists: `∀ i, c.Preserves i → y.regs i = x.regs i`. -/
private meta def execFrame? (he ty : Expr) (J : Name) : MetaM (Option Frame) := do
  if J == ``ExecWithin && ty.getAppNumArgs == 7 then
    let args := ty.getAppArgs
    let B := args[0]!; let r := args[1]!; let w := args[2]!
    let c := args[3]!; let x := args[4]!; let y := args[5]!; let T := args[6]!
    let finR := mkApp (mkConst ``Fin) r
    let presTy := mkApp4 (mkConst ``Code.Preserves) B r (.bvar 0) c
    let body := mkAppN (mkConst ``ExecWithin.regs_eq)
      #[B, r, w, T, c, x, y, .bvar 1, he, .bvar 0]
    let proof := mkLambda `i .default finR (mkLambda `hi .default presTy body)
    let eqTy := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Nat)
      (mkApp3 (mkConst ``Data.regs) r y (.bvar 1))
      (mkApp3 (mkConst ``Data.regs) r x (.bvar 1))
    let type := mkForall `i .default finR (mkForall `hi .default presTy eqTy)
    return some { proof, type, name := m!"{he}.regs_eq" }
  let lemmaName := if J == ``Cslib.Program.Exec then ``Exec.regs_eq else J ++ `regs_eq
  unless (← getEnv).contains lemmaName do return none
  withNewMCtxDepth do
    let c ← mkConstWithFreshMVarLevels lemmaName
    let (xs, bis, _) ← forallMetaTelescope (← inferType c)
    let some idx := bis.findIdx? (· == .default) | return none
    unless ← isDefEq (← inferType xs[idx]!) ty do return none
    unless ← isDefEq xs[idx]! he do return none
    let proof := (← abstractMVars (mkAppN c xs) (levels := false)).expr
    if proof.hasMVar then return none
    return some { proof, type := ← inferType proof, name := m!"{he}.regs_eq" }

/-- Whether `ty` states a frame, `∀ xs, s'.regs i = s.regs i` with `i` among `xs` and the later
state `s'` not depending on `xs`; returns `s'`. -/
private meta def frameState? (ty : Expr) : Option Expr := do
  guard ty.isForall
  let (_, lhs, rhs) ← ty.getForallBody.eq?
  let (_, s', i) ← read? lhs
  let (_, _, i') ← read? rhs
  guard (i.isBVar && i == i' && !s'.hasLooseBVars)
  return s'

/-- Whether a type telescope includes a parameter that may be a `Fin _ → _` function (e.g. a bare
register-bank function `v : Fin r → ℕ` or a reducible alias / type parameter for one). -/
private meta def hasFinFnParam (ty : Expr) : MetaM Bool := do
  match ty with
  | .forallE _ dom body _ =>
    let domC := dom.cleanupAnnotations
    let isFinFn ← match domC with
      | .forallE _ d _ _ =>
        let dC := d.cleanupAnnotations
        if dC.isAppOfArity ``Fin 1 || dC.isBVar then pure true
        else match dC.getAppFn.constName? with
          | some n => isReducible n
          | none => pure false
      | _ =>
        if domC.isBVar then pure true
        else match domC.getAppFn.constName? with
          | some n => isReducible n
          | none => pure false
    if isFinFn then return true
    hasFinFnParam body
  | _ => return false

/-- Whether a `Prop`-valued structure `c` can contain any register, memory (when `includeMem`),
or execution fact directly or via nested `Prop` structures (cached per `scan`). -/
private meta partial def structMayHaveFrameField (env : Environment) (includeMem : Bool)
    (memo : IO.Ref (Std.HashMap (Name × ℕ) Bool)) (c : Name) (depth : ℕ := 0) : MetaM Bool := do
  if depth ≥ 3 then return false
  let key := (c, depth)
  if let some b := (← memo.get)[key]? then return b
  if !isStructure env c then
    memo.modify (·.insert key false)
    return false
  let some info := env.find? c | return false
  unless info.type.getForallBody.isProp do
    memo.modify (·.insert key false)
    return false
  let allowBVarEq := includeMem || (← hasFinFnParam info.type)
  let mut relevant := false
  for field in getStructureFields env c do
    let some proj := getProjFnForField? env c field | continue
    let some pInfo := env.find? proj | continue
    let fTy := pInfo.type.getForallBody
    let fTyC := fTy.cleanupAnnotations
    if fTyC.getAppFn.isBVar then
      relevant := true; break
    let hasRelevantConst := (fTy.find? fun e =>
      match e.constName? with
      | some n =>
        n == ``Data || n == ``Data.regs || (includeMem && n == ``Data.mem) ||
        n == ``ExecWithin || n == ``Cslib.Program.Exec || n == ``And
      | none => false).isSome
    if hasRelevantConst then
      relevant := true; break
    -- Also check polymorphic/reducible `Eq` fields (e.g. `abbrev State := Data r`) and equations
    -- whose LHS applies a parameter (`bvar`) to an argument (e.g. `mem a = v` or `v i = val`).
    if let some (α, lhs, _) := fTyC.eq? then
      let αC := α.cleanupAnnotations
      let αMayBeData ← if αC.isBVar then pure true
        else match αC.getAppFn.constName? with
          | some n => isReducible n
          | none => pure false
      if αMayBeData || (allowBVarEq && lhs.cleanupAnnotations.getAppFn.isBVar) then
        relevant := true; break
    if let .const sub _ := fTyC.getAppFn then
      if env.contains (sub ++ `regs_eq) ||
          (sub != c && (← structMayHaveFrameField env includeMem memo sub (depth + 1))) then
        relevant := true; break
  memo.modify (·.insert key relevant)
  return relevant

/-- Whether a local declaration type has a known non-`Prop` value type head that can be skipped
during `RegsFrame.scan`. -/
private meta def isNonPropScanHead (ty : Expr) : Bool :=
  match ty.cleanupAnnotations.getAppFn.constName? with
  | some n =>
    n == ``Nat || n == ``Int || n == ``Bool || n == ``Fin || n == ``Data ||
    n == ``Cslib.Program.Code || n == ``Basis || n == ``List || n == ``Array ||
    n == ``Option || n == ``LE.le || n == ``LT.lt || n == ``GE.ge || n == ``GT.gt ||
    n == ``Ne || n == ``Not || n == ``Fits
  | none => false

/-- Record the fact `h : ty`: a value, a frame, an execution, or a conjunction or `Prop`-valued
structure, whose components are recorded in turn. -/
private meta partial def addFact (includeMem : Bool)
    (structMemo : IO.Ref (Std.HashMap (Name × ℕ) Bool))
    (regCache : IO.Ref EvalCache) (h ty : Expr) (depth : ℕ := 0) : StateT Facts MetaM Unit := do
  let ty := ty.cleanupAnnotations
  if isNonPropScanHead ty then return
  let addFrame (f : Frame) (s' : Expr) : StateT Facts MetaM Unit :=
    modify fun F => { F with frames := F.frames.insert s' ((F.frames.getD s' #[]).push f) }
  if let some (α, lhs, rhs) := ty.eq? then
    let mut isNat := α.isConstOf ``Nat
    if !isNat then
      let αR ← whnfR α
      if αR.isAppOfArity ``Data 1 then
        let r := αR.appArg!
        let lhsC := lhs.cleanupAnnotations
        let rhsC := rhs.cleanupAnnotations
        if lhsC != rhsC && (rhsC.find? (· == lhsC)).isNone then
          let pfRegs ← withLocalDeclD `i (mkApp (mkConst ``Fin) r) fun i => do
            let hRegs ← mkAppM ``congrArg #[mkApp (mkConst ``Data.regs) r, h]
            mkLambdaFVars #[i] (← mkCongrFun hRegs i)
          addFrame { proof := pfRegs, type := ← inferType pfRegs, name := m!"{h}" } lhsC
          if includeMem then
            let pfMem ← mkAppM ``congrArg #[mkApp (mkConst ``Data.mem) r, h]
            modify fun F => { F with memEqs := F.memEqs.insert lhsC (rhsC, pfMem) }
        return
      isNat := αR.isConstOf ``Nat
    if let some (r, s, i) := read? lhs then
      if (rhs.find? (· == lhs)).isSome then return
      let key := (s, ← regKeyCached (some regCache) r i)
      -- A value is not replaced by an equation between two reads of the register.
      if !((read? rhs).isSome && (← get).values.contains key) then
        modify fun F => { F with values := F.values.insert key (rhs, h) }
      -- When `h : (parent.comap f).regs i = rhs`, also record `(parent, f i) ↦ rhs` so reads with
      -- different syntactic wrappers around `Data.comap` (e.g. `64` vs `BoxTable.registers`) share
      -- the canonical key on `parent`.
      if s.isAppOfArity ``Data.comap 4 then
        let args := s.getAppArgs
        let pKey := (args[3]!, ← regKeyCached (some regCache) args[1]! (mkApp args[2]! i))
        if !((read? rhs).isSome && (← get).values.contains pKey) then
          modify fun F => { F with values := F.values.insert pKey (rhs, h) }
    else if includeMem && (memProj? lhs).isSome then
      if let (some (_, s'), some (_, s)) := (memProj? lhs, memProj? rhs) then
        if s' != s then
          modify fun F => { F with memEqs := F.memEqs.insert s' (s, h) }
    else if includeMem && (memRead? lhs).isSome then
      if let some (_, s, a) := memRead? lhs then
        if (rhs.find? (· == lhs)).isSome then return
        let key := (s, a)
        if (memRead? rhs).isSome && (← get).memValues.contains key then return
        modify fun F => { F with memValues := F.memValues.insert key (rhs, h) }
    else if isNat then
      if let some (r, v, i) ← finFnRead? lhs then
        if (rhs.find? (· == lhs)).isSome then return
        let key := (v, ← regKeyCached (some regCache) r i)
        unless (← get).values.contains key do
          modify fun F => { F with values := F.values.insert key (rhs, h) }
    return
  else if let some s' := frameState? ty then
    addFrame { proof := h, type := ty, name := m!"{h}" } s'
  else if ty.isForall then
    return
  else if let some (p, q) := ty.and? then
    addFact includeMem structMemo regCache (mkApp3 (mkConst ``And.left) p q h) p depth
    addFact includeMem structMemo regCache (mkApp3 (mkConst ``And.right) p q h) q depth
  else
    let .const c lvls := ty.getAppFn | return
    if let some f ← execFrame? h ty c then
      if let some s' := frameState? f.type then addFrame f s'
      return
    let env ← getEnv
    unless depth < 3 && (← structMayHaveFrameField env includeMem structMemo c depth) do return
    let tyArgs := ty.getAppArgs
    for field in getStructureFields env c do
      let some proj := getProjFnForField? env c field | continue
      let p := mkApp (mkAppN (mkConst proj lvls) tyArgs) h
      addFact includeMem structMemo regCache p (← inferType p) (depth + 1)

private meta def scanImpl (includeMem : Bool) : MetaM Facts := do
  let mut F : Facts := {}
  let structMemo ← IO.mkRef ({} : Std.HashMap (Name × ℕ) Bool)
  let regCache ← mkEvalCache
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if isNonPropScanHead d.type then continue
    (_, F) ← (addFact includeMem structMemo regCache d.toExpr (← instantiateMVars d.type)).run F
  return F

/-- The facts about registers among the hypotheses. -/
meta def scan : MetaM Facts := scanImpl true

/-- Register-only context scan for `regs_frame` and `tryProve`, skipping memory-only equalities
and structures such as `Stored L P z.mem`. -/
private meta def scanRegs : MetaM Facts := scanImpl false

/-- A proof of `Function.Injective f` for a register map `f : Fin r → Fin s`: checks local
context, standard `Fin` embeddings (`castAdd`, `castLE`, `natAdd`), linear `Fin.mk` definitions
via `omega` on `Fin.val`, and closed `decide`. -/
meta def proveBankInjective? (f : Expr) : MetaM (Option Expr) :=
    withAtLeastTransparency .default do
  let f ← instantiateMVars f
  if let some hf ← WP.Exec.injective? f then return some hf
  match f.getAppFn.constName? with
  | some ``Fin.castAdd =>
    let args := f.getAppArgs
    if args.size == 2 then
      return some (mkApp2 (mkConst ``Fin.castAdd_injective) args[0]! args[1]!)
  | some ``Fin.castLE =>
    let args := f.getAppArgs
    if args.size == 3 then
      return some (mkApp3 (mkConst ``Fin.castLE_injective) args[1]! args[0]! args[2]!)
  | some ``Fin.natAdd =>
    let args := f.getAppArgs
    if args.size == 2 then
      return some (mkApp2 (mkConst ``Fin.natAdd_injective) args[0]! args[1]!)
  | _ => pure ()
  let fty ← whnf (← inferType f)
  let .forallE _ dom cod _ := fty | return none
  let_expr Fin r := ← whnfR dom | return none
  let_expr Fin s := ← whnfR cod | return none
  let saved ← saveState
  -- Unfold a linear `Fin.mk` / `Fin.castAdd` / `Fin.castLE` / `Fin.natAdd` wrapper directly using
  -- `omega` on `Fin.val` (handles e.g. `boxBank : Fin 64 → Fin 160` in O(1), no 64×64 `decide`).
  try
    let hp ← mkAppM ``Function.Injective #[f]
    let g ← mkFreshExprSyntheticOpaqueMVar hp
    let (fv, g1) ← g.mvarId!.introN 3
    let ok ← g1.withContext do
      let x := mkFVar fv[0]!
      let y := mkFVar fv[1]!
      let h := mkFVar fv[2]!
      let valEq ← mkAppM ``congrArg #[mkApp (mkConst ``Fin.val) s, h]
      let fx ← whnfD (mkApp f x)
      let fy ← whnfD (mkApp f y)
      let vx? := if fx.isAppOfArity ``Fin.mk 3 then some (fx.getArg! 1) else none
      let vy? := if fy.isAppOfArity ``Fin.mk 3 then some (fy.getArg! 1) else none
      match vx?, vy? with
      | some vx, some vy =>
        let eqTy ← mkEq vx vy
        let valGoal ← mkFreshExprSyntheticOpaqueMVar (← mkEq (mkApp2 (mkConst ``Fin.val) r x)
          (mkApp2 (mkConst ``Fin.val) r y))
        if ← isDefEq (← inferType valEq) eqTy then
          let hval ← mkExpectedTypeHint valEq eqTy
          let some gContra ← valGoal.mvarId!.falseOrByContra | return false
          let ok ← gContra.withContext do
            let some neg := (← getLCtx).lastDecl | return false
            Lean.Elab.Tactic.Omega.omega [neg.toExpr, hval] gContra
            return true
          unless ok do return false
          g1.assign (mkApp4 (mkConst ``Fin.ext) r x y (← instantiateMVars valGoal))
          return true
        else
          return false
      | _, _ => return false
    if ok then
      return some (← instantiateMVars g)
  catch _ => pure ()
  saved.restore
  let hp ← mkAppM ``Function.Injective #[f]
  if let some (some hf) ← WP.Exec.decideClosed? hp then return some hf
  return none

/-- Prove `c.Preserves i` structurally across shared programs and register renamings, even when
`c` contains free variables in its constant operands. -/
private meta partial def provePreserves? (c i : Expr) (fuel : ℕ := 64) :
    MetaM (Option Expr) := withAtLeastTransparency .default do
  if fuel == 0 then return none
  let c ← whnfD c
  match c.getAppFn.constName? with
  | some ``Cslib.Program.Code.skip => return some (mkConst ``True.intro)
  | some ``Cslib.Program.Code.seq =>
    let args := c.getAppArgs
    unless args.size == 4 do return none
    let some h1 ← provePreserves? args[2]! i (fuel - 1) | return none
    let some h2 ← provePreserves? args[3]! i (fuel - 1) | return none
    mkAppM ``And.intro #[h1, h2]
  | some ``Cslib.Program.Code.branch =>
    let args := c.getAppArgs
    unless args.size == 5 do return none
    let some h1 ← provePreserves? args[3]! i (fuel - 1) | return none
    let some h2 ← provePreserves? args[4]! i (fuel - 1) | return none
    mkAppM ``And.intro #[h1, h2]
  | some ``Cslib.Program.Code.loop | some ``Cslib.Program.Code.loopUntil =>
    let args := c.getAppArgs
    unless args.size == 4 do return none
    provePreserves? args[3]! i (fuel - 1)
  | some ``Cslib.Program.Code.op =>
    let_expr Fin r := ← whnfR (← inferType i) | return none
    let primitive ← whnfR (c.getArg! 2)
    if primitive.isAppOfArity ``Sum.inr 3 then
      let draw := primitive.getArg! 2
      let dst ← mkAppM ``Prod.fst #[draw]
      let some dv ← WP.Exec.regValue? r dst | return none
      let some iv ← WP.Exec.regValue? r i | return none
      if dv == iv then return none
      return some (← mkDecideProof (mkNot (← mkEq dst i)))
    let some o ← WP.Exec.dataOp? primitive | return none
    let dest ← whnfD (← mkAppM ``Op.dest #[o])
    match_expr dest with
    | Option.none _ =>
      let pf ← mkAppM ``Ne.symm #[← mkAppM ``Option.some_ne_none #[i]]
      let p ← mkAppM ``Code.Preserves #[i, c]
      if ← isDefEq (← inferType pf) p then return some (← mkExpectedTypeHint pf p)
      return none
    | Option.some _ d =>
      let p ← mkAppM ``Code.Preserves #[i, c]
      let some dv ← WP.Exec.regValue? r d | return none
      let some iv ← WP.Exec.regValue? r i | return none
      if dv == iv then return none
      let hne ← mkDecideProof (mkNot (← mkEq d i))
      let someD ← mkAppM ``Option.some #[d]
      let someI ← mkAppM ``Option.some #[i]
      let pf ← withLocalDeclD `h (← mkEq someD someI) fun h => do
        let heq ← mkAppM ``Option.some.inj #[h]
        mkLambdaFVars #[h] (mkApp hne heq)
      if ← isDefEq (← inferType pf) p then return some (← mkExpectedTypeHint pf p)
      return none
    | _ => return none
  | some ``Code.rename =>
    let args := c.getAppArgs
    unless args.size == 5 do return none
    let f := args[3]!
    let sub := args[4]!
    if let some hne ← WP.Exec.forallRangeNe? f i then
      return some (← mkAppM ``Code.preserves_rename_of_forall_ne #[sub, f, i, hne])
    let pne ← withLocalDeclD `j (mkApp (mkConst ``Fin) args[1]!) fun j => do
      mkForallFVars #[j] (mkNot (← mkEq (mkApp f j) i))
    if let some (some hne) ← WP.Exec.decideClosed? pne then
      return some (← mkAppM ``Code.preserves_rename_of_forall_ne #[sub, f, i, hne])
    return none
  | _ => return none

/-- A proof of the closed proposition `p` by evaluating its `Decidable` instance in the kernel, as
`decide +kernel` does: the kernel checks a lemma that states `p`.

When the kernel rejects the lemma, `addDecl` keeps its statement in the environment as an axiom,
so that later declarations still elaborate. A proposition that is false must leave no such axiom
behind, so a failure restores the state. -/
private meta def decideKernel? (p : Expr) : MetaM (Option Expr) := do
  if p.hasFVar || p.hasMVar || p.hasLevelParam then return none
  let some inst ← synthInstance? (mkApp (mkConst ``Decidable) p) | return none
  let pf := mkApp3 (mkConst ``of_decide_eq_true) p inst
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
  let saved ← saveState
  try
    return some (mkConst (← withOptions (Elab.async.set · false) <| mkAuxLemma [] p pf))
  catch _ =>
    saved.restore
    return none

/-- Build `of_decide_eq_true (p := p) (inst := inst) rfl`. -/
private meta def mkOfDecideEqTrue (p inst : Expr) : Expr :=
  mkApp3 (mkConst ``of_decide_eq_true) p inst
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))

/-- Fast direct proof/refutation of `a ≠ b` (or `¬ a = b`) on `Fin r` when both sides evaluate
to concrete register numbers, avoiding typeclass search for `Decidable (a ≠ b)` and MetaM `whnf`. -/
private meta def mkFinNeProof (r finR a b : Expr) : Expr :=
  let eqP := mkApp3 (mkConst ``Eq [.succ .zero]) finR a b
  let neP := mkApp3 (mkConst ``Ne [.succ .zero]) finR a b
  let decNot := mkApp2 (mkConst ``instDecidableNot) eqP
    (mkApp3 (mkConst ``instDecidableEqFin) r a b)
  mkOfDecideEqTrue neP decNot

/-- Unfold a concrete `List` expression (possibly behind 0-arg constants or `cons`) into its
elements, preserving the exact head expressions. -/
private meta def unfoldFinList? (l : Expr) (fuel : ℕ := 128) :
    MetaM (Option (Array Expr × Bool)) := do
  let env ← getEnv
  let mut cur := l.cleanupAnnotations
  let mut unfolded := false
  let mut elems : Array Expr := #[]
  for _ in [:fuel] do
    cur := cur.cleanupAnnotations
    if cur.isAppOfArity ``List.nil 1 then
      return some (elems, unfolded)
    else if cur.isAppOfArity ``List.cons 3 then
      elems := elems.push (cur.getArg! 1)
      cur := cur.getArg! 2
    else if let .const c [] := cur then
      match env.find? c with
      | some (.defnInfo info) =>
        cur := info.value
        unfolded := true
      | _ => return none
    else
      let cur' ← whnfD cur
      if cur' == cur then return none
      cur := cur'
      unfolded := true
  return none

/-- Build a direct proof of `a ∉ l` for a concrete list `elems` of `Fin r` registers without
typeclass synthesis (`List.instDecidableMemOfLawfulBEq`) or MetaM `whnf`. -/
private meta def buildFinListNotMem (r finR a : Expr) (elems : Array Expr) : Expr := Id.run do
  let mut tail := mkApp (mkConst ``List.nil [.zero]) finR
  let mut pf := mkApp2 (mkConst ``List.not_mem_nil [.zero]) finR a
  for idx in [:elems.size] do
    let y := elems[elems.size - 1 - idx]!
    let hne := mkFinNeProof r finR a y
    pf := mkApp6 (mkConst ``List.not_mem_cons_of_ne_of_not_mem [.zero]) finR a y tail hne pf
    tail := mkApp3 (mkConst ``List.cons [.zero]) finR y tail
  return pf

/-- Fast structural decider for common closed register-frame premises (`Fin` equalities /
disequalities, `ℕ` inequalities on literals/`Fin.val`, `Fin` list membership/non-membership,
conjunctions, and `Set` membership such as `keptRegs`), avoiding typeclass search and `whnf`. -/
private meta partial def decideFast? (p : Expr) (fuel : ℕ := 8) :
    MetaM (Option (Option Expr)) := do
  if fuel == 0 || p.hasFVar || p.hasMVar || p.hasLevelParam then return none
  let pc := p.cleanupAnnotations
  -- `a ≠ b` or `¬ (a = b)` on `Fin r`
  if pc.isAppOfArity ``Ne 3 then
    let αC := (pc.getArg! 0).cleanupAnnotations
    if αC.isAppOfArity ``Fin 1 then
      let r := αC.appArg!
      let a := pc.getArg! 1
      let b := pc.getArg! 2
      if let (some av, some bv) := (← fastRegValue? r a, ← fastRegValue? r b) then
        if av == bv then return some none
        return some (some (mkFinNeProof r αC a b))
  else if pc.isAppOfArity ``Eq 3 then
    let αC := (pc.getArg! 0).cleanupAnnotations
    if αC.isAppOfArity ``Fin 1 then
      let r := αC.appArg!
      let a := pc.getArg! 1
      let b := pc.getArg! 2
      if let (some av, some bv) := (← fastRegValue? r a, ← fastRegValue? r b) then
        if av != bv then return some none
        return some (some (mkOfDecideEqTrue p (mkApp3 (mkConst ``instDecidableEqFin) r a b)))
  else if pc.isAppOfArity ``LE.le 4 && (pc.getArg! 0).cleanupAnnotations.isConstOf ``Nat &&
      (pc.getArg! 1).cleanupAnnotations.isConstOf ``instLENat then
    let a := pc.getArg! 2
    let b := pc.getArg! 3
    if let (some av, some bv) := (← fastNatVal? a, ← fastNatVal? b) then
      if av > bv then return some none
      return some (some (mkOfDecideEqTrue p (mkApp2 (mkConst ``Nat.decLe) a b)))
  else if pc.isAppOfArity ``LT.lt 4 && (pc.getArg! 0).cleanupAnnotations.isConstOf ``Nat &&
      (pc.getArg! 1).cleanupAnnotations.isConstOf ``instLTNat then
    let a := pc.getArg! 2
    let b := pc.getArg! 3
    if let (some av, some bv) := (← fastNatVal? a, ← fastNatVal? b) then
      if av ≥ bv then return some none
      return some (some (mkOfDecideEqTrue p (mkApp2 (mkConst ``Nat.decLt) a b)))
  else if pc.isAppOfArity ``And 2 then
    let p1 := pc.getArg! 0
    let p2 := pc.getArg! 1
    match ← decideFast? p1 (fuel - 1) with
    | some none => return some none
    | some (some h1) =>
      match ← decideFast? p2 (fuel - 1) with
      | some none => return some none
      | some (some h2) => return some (some (mkApp4 (mkConst ``And.intro) p1 p2 h1 h2))
      | none => return none
    | none => return none
  else if pc.isAppOfArity ``Not 1 then
    let inner := pc.appArg!.cleanupAnnotations
    if inner.isAppOfArity ``Eq 3 then
      let αC := (inner.getArg! 0).cleanupAnnotations
      if αC.isAppOfArity ``Fin 1 then
        let r := αC.appArg!
        let a := inner.getArg! 1
        let b := inner.getArg! 2
        if let (some av, some bv) := (← fastRegValue? r a, ← fastRegValue? r b) then
          if av == bv then return some none
          let decNot := mkApp2 (mkConst ``instDecidableNot) inner
            (mkApp3 (mkConst ``instDecidableEqFin) r a b)
          return some (some (mkOfDecideEqTrue p decNot))
    else if inner.isAppOfArity ``Membership.mem 5 &&
        (inner.getArg! 2).cleanupAnnotations.isAppOf ``List.instMembership then
      let αC := (inner.getArg! 0).cleanupAnnotations
      if αC.isAppOfArity ``Fin 1 then
        let r := αC.appArg!
        let lExpr := inner.getArg! 3
        let a := inner.getArg! 4
        if let some av ← fastRegValue? r a then
          if let some (elems, unfolded) ← unfoldFinList? lExpr then
            let mut allConcrete := true
            for y in elems do
              match ← fastRegValue? r y with
              | some yv => if yv == av then return some none
              | none => allConcrete := false; break
            if allConcrete then
              let rawPf := buildFinListNotMem r αC a elems
              let pf ← if unfolded then mkExpectedTypeHint rawPf p else pure rawPf
              return some (some pf)
  else if pc.isAppOfArity ``Membership.mem 5 &&
      (pc.getArg! 1).cleanupAnnotations.isAppOf ``Set then
    let p' ← whnfD pc
    if p' != pc then
      if let some res ← decideFast? p' (fuel - 1) then
        match res with
        | none => return some none
        | some h => return some (some (← mkExpectedTypeHint h p))
  return none

/-- Prove the premise `p` of a frame: by evaluation if it has no free variables, in the kernel (or
structurally for parameterized programs) for `c.Preserves i`, also after unfolding a predicate
introduced by `let`, and otherwise by a hypothesis. -/
private meta def discharge (p : Expr) (cache? : Option (IO.Ref EvalCache) := none) :
    MetaM (Option Expr) := do
  let p ← instantiateMVars p
  if p.hasExprMVar then return none
  let isClosed := !p.hasFVar && !p.hasLevelParam
  if let some ref := cache? then
    let c ← ref.get
    if let some (hit, alwaysValid) := c.disch[p]? then
      let lctx ← getLCtx
      match hit with
      | some h =>
        if fvarsIn lctx h then
          return some h
      | none =>
        if alwaysValid || lctx.numIndices == c.baseLCtx.numIndices then
          return none
  let save (res : Option Expr) (decidedFalse : Bool := false) : MetaM (Option Expr) := do
    if let some ref := cache? then
      let c ← ref.get
      match res with
      | some h =>
        if !h.hasExprMVar && fvarsIn c.baseLCtx h then
          ref.modify fun c => { c with disch := c.disch.insert p (some h, true) }
      | none =>
        if isClosed && (decidedFalse || (← getLCtx).numIndices == c.baseLCtx.numIndices) then
          ref.modify fun c => { c with disch := c.disch.insert p (none, decidedFalse) }
    return res
  if p.isAppOf ``Code.Preserves then
    if let some h ← decideKernel? p then return ← save (some h)
    if p.getAppArgs.size == 4 then
      let saved ← saveState
      try
        if let some h ← provePreserves? (p.getArg! 3) (p.getArg! 2) then
          return ← save (some h)
      catch _ => pure ()
      saved.restore
  else if let some r ← decideFast? p then
    match r with
    | some h => return ← save (some h)
    | none => return ← save none (decidedFalse := true)
  else if let some r ← WP.Exec.decideClosed? p then
    return ← save r (decidedFalse := r.isNone)
  else
    let q ← Core.betaReduce (← zetaReduce p)
    if q != p then
      if let some r ← decideFast? q then
        match r with
        | some h => return ← save (some (← mkExpectedTypeHint h p))
        | none => return ← save none (decidedFalse := true)
      if let some (some h) ← WP.Exec.decideClosed? q then
        return ← save (some (← mkExpectedTypeHint h p))
  save (← WP.Exec.assumption? p)

/-- Whether `p` has a known `Prop`-valued head, avoiding `isProp`/`inferType` on common
register-frame premises. -/
private meta def isKnownPropHead (p : Expr) : Bool :=
  match p.cleanupAnnotations.getAppFn.constName? with
  | some n =>
    n == ``Ne || n == ``Not || n == ``Eq || n == ``LE.le || n == ``LT.lt ||
    n == ``GE.ge || n == ``GT.gt || n == ``And || n == ``Or ||
    n == ``Membership.mem || n == ``Code.Preserves
  | none => false

/-- Direct zero-metavariable application of a standard frame
`∀ (i : Fin r) (h₁ : P₁ i) … (hₖ : Pₖ i), s'.regs i = s.regs i` to `e = s'.regs i₀`, avoiding
`forallMetaTelescope` and `isDefEq` when the state and register bank match syntactically. -/
private meta def applyFrameDirect? (f : Frame) (eR eS eIdx : Expr)
    (cache? : Option (IO.Ref EvalCache)) : MetaM (Option (Except (Option Expr) (Expr × Expr))) := do
  let .forallE _ dom0 rest0 _ := f.type | return none
  let dom0C := dom0.cleanupAnnotations
  unless dom0C.isAppOfArity ``Fin 1 && dom0C.appArg! == eR do return none
  let mut cur := rest0
  let mut premDoms : Array Expr := #[]
  while cur.isForall do
    let .forallE _ d b _ := cur | break
    premDoms := premDoms.push d
    cur := b
  let some (_, lhs, rhs) := cur.cleanupAnnotations.eq? | return none
  let some (rL, sL, iL) := read? lhs | return none
  let some (rR, sR, iR) := read? rhs | return none
  let k := premDoms.size
  unless iL == .bvar k && iR == .bvar k && rL == eR && rR == eR && sL == eS &&
      !sR.hasLooseBVars do
    return none
  let mut subst : Array Expr := #[eIdx]
  for dom in premDoms do
    let p := if dom.hasLooseBVars then dom.instantiateRev subst else dom
    unless isKnownPropHead p || (← isProp p) do return none
    let some h ← discharge p cache? | return some (.error (some p))
    subst := subst.push h
  return some (.ok (mkApp3 (mkConst ``Data.regs) eR sR eIdx, mkAppN f.proof subst))

/-- Apply the frame `f` to the read `e`, `s'.regs i`: the read `s.regs i` it equals and the proof,
or the premise of `f` that could not be proved. -/
private meta def applyFrame (f : Frame) (e : Expr) (cache? : Option (IO.Ref EvalCache) := none) :
    MetaM (Except (Option Expr) (Expr × Expr)) := do
  if let some (eR, eS, eIdx) := read? e then
    if let some res ← applyFrameDirect? f eR eS eIdx cache? then
      return res
  withNewMCtxDepth do
    let (xs, _, body) ← forallMetaTelescope f.type
    let some (_, lhs, rhs) := body.eq? | return .error none
    unless ← withReducible (isDefEq lhs e) do return .error none
    for x in xs do
      let x' ← instantiateMVars x
      unless x'.isMVar do continue
      let p ← instantiateMVars (← inferType x')
      unless ← isProp p do return .error none
      let some h ← discharge p cache? | return .error (some p)
      x'.mvarId!.assign h
    return .ok (← instantiateMVars rhs, ← instantiateMVars (mkAppN f.proof xs))

/-- The reads that could not be followed further, each with the frames of its state and the
premise of each that could not be proved. -/
meta abbrev Stuck := Array (Expr × Array (MessageData × Expr))

/-- Reduce a single register read `d.regs j` across `Data.extend`:
* `(y.extend f x).regs (f i) = y.regs i` using `proveBankInjective? f`
* `(y.extend f x).regs j = x.regs j` when a hypothesis gives `j ∉ Set.range f` or `∀ k, f k ≠ j`
* `Fin.castAdd` / `Fin.castLE` / `Fin.natAdd` numeric and symbolic embeddings
* closed finite banks `f : Fin n → Fin s` with literal `j`. -/
meta def reduceExtendRegs? (r s f y x j : Expr) : MetaM (Option (Expr × Expr)) :=
    withAtLeastTransparency .default do
  if let .app f' a := j then
    if f' == f then
      if let some hf ← proveBankInjective? f then
        let hEq ← mkEqRefl j
        let pf ← mkAppM ``Data.extend_regs_of_eq #[hf, y, x, a, j, hEq]
        return some (mkApp3 (mkConst ``Data.regs) r y a, pf)
  if let some hne ← WP.Exec.forallRangeNe? f j then
    let pf ← mkAppM ``Data.extend_regs_of_forall_ne #[y, x, j, hne]
    return some (mkApp3 (mkConst ``Data.regs) s x j, pf)
  let saved ← saveState
  try
    let rangeF ← mkAppM ``Set.range #[f]
    let memNot := mkNot (← mkAppM ``Membership.mem #[rangeF, j])
    if let some hj ← WP.Exec.assumption? memNot then
      let pf ← mkAppM ``Data.extend_regs_of_notMem #[y, x, hj]
      return some (mkApp3 (mkConst ``Data.regs) s x j, pf)
  catch _ => saved.restore
  if f.isAppOfArity ``Fin.castLE 3 then
    let rVal? ← getNatValue? (← whnf r)
    let jVal? ← WP.Exec.regValue? s j
    if let (some rv, some jv) := (rVal?, jVal?) then
      if jv < rv then
        let i ← mkNumeral (mkApp (mkConst ``Fin) r) jv
        if let some hf ← proveBankInjective? f then
          let hEq ← mkDecideProof (← mkEq (mkApp f i) j)
          let pf ← mkAppM ``Data.extend_regs_of_eq #[hf, y, x, i, j, hEq]
          return some (mkApp3 (mkConst ``Data.regs) r y i, pf)
      else
        let hle ← mkDecideProof (← mkAppM ``LE.le #[r, mkApp2 (mkConst ``Fin.val) s j])
        let pf ← mkAppOptM ``Data.extend_castLE_regs_of_le
          #[some r, some s, some (f.getArg! 2), some y, some x, some j, some hle]
        return some (mkApp3 (mkConst ``Data.regs) s x j, pf)
  let some n ← getNatValue? (← whnf r) | return none
  let some jv ← WP.Exec.regValue? s j | return none
  if jv < n then
    let i ← mkNumeral (mkApp (mkConst ``Fin) r) jv
    if let some iv ← WP.Exec.regValue? s (mkApp f i) then
      if iv == jv then
        if let some hf ← proveBankInjective? f then
          let h ← mkDecideProof (← mkEq (mkApp f i) j)
          let pf ← mkAppM ``Data.extend_regs_of_eq #[hf, y, x, i, j, h]
          return some (mkApp3 (mkConst ``Data.regs) r y i, pf)
  if n ≤ 64 then
    for k in [:n] do
      let i ← mkNumeral (mkApp (mkConst ``Fin) r) k
      let some iv ← WP.Exec.regValue? s (mkApp f i) | return none
      if iv == jv then
        let some hf ← proveBankInjective? f | return none
        let h ← mkDecideProof (← mkEq (mkApp f i) j)
        let pf ← mkAppM ``Data.extend_regs_of_eq #[hf, y, x, i, j, h]
        return some (mkApp3 (mkConst ``Data.regs) r y i, pf)
    let hp := mkAppN (mkConst ``Data.extend_regs_of_forall_ne) #[r, s, f, y, x, j]
    let .forallE _ p _ _ ← inferType hp | return none
    if let some (some hi) ← WP.Exec.decideClosed? p then
      return some (mkApp3 (mkConst ``Data.regs) s x j, mkApp hp hi)
  return none

/-- Reduce `(s.comap f).regs i`: first cancel `(y.extend f x).comap f = y` (peeking through a
`let`-binding `u := y.extend f x` without losing `y`), then otherwise unfold to `s.regs (f i)`. -/
private meta def reduceComapRegs? (r s f x i : Expr) : MetaM (Option (Expr × Expr)) := do
  let xExpanded ← match x with
    | .fvar fv => do
      match ← fv.getValue? with
      | some v => pure v
      | none => pure x
    | _ => pure x
  match_expr xExpanded with
  | Data.extend r' _ f' y caller =>
    if (← isDefEq f f') then
      if let some hf ← proveBankInjective? f then
        let hComap ← mkAppM ``Data.comap_extend #[hf, y, caller]
        let regFn ← withLocalDeclD `_d (mkApp (mkConst ``Data) r') fun d =>
          mkLambdaFVars #[d] (mkApp3 (mkConst ``Data.regs) r' d i)
        let pf ← mkCongrArg regFn hComap
        return some (mkApp3 (mkConst ``Data.regs) r' y i, pf)
    let pf := mkAppN (mkConst ``Data.comap_regs) #[r, s, f, x, i]
    return some (mkApp3 (mkConst ``Data.regs) s x (mkApp f i), pf)
  | _ =>
    let pf := mkAppN (mkConst ``Data.comap_regs) #[r, s, f, x, i]
    return some (mkApp3 (mkConst ``Data.regs) s x (mkApp f i), pf)

/-- Reduce `(x.havoc c v m).regs i` when `SymbolicExec.Havoc` is imported: to `x.regs i` when
`c.Preserves i` holds (by kernel decision, structural check on parameterized code, or hypothesis),
and to `v i` when `¬c.Preserves i` holds. -/
private meta def reduceHavocRegs? (B r c x v m i : Expr) : MetaM (Option (Expr × Expr)) := do
  let env ← getEnv
  let presLem := `Cslib.WordRAM.Data.havoc_regs_of_preserves
  let notPresLem := `Cslib.WordRAM.Data.havoc_regs_of_not_preserves
  unless env.contains presLem do return none
  let presProp := mkApp4 (mkConst ``Code.Preserves) B r i c
  if let some hp ← discharge presProp then
    let pf ← mkAppOptM presLem
      #[some B, some r, some c, some i, some hp, some x, some v, some m]
    return some (mkApp3 (mkConst ``Data.regs) r x i, pf)
  if env.contains notPresLem then
    let notPresProp := mkNot presProp
    let hnp? ← match ← WP.Exec.decideClosed? notPresProp with
      | some (some h) => pure (some h)
      | _ => WP.Exec.assumption? notPresProp
    if let some hnp := hnp? then
      let pf ← mkAppOptM notPresLem
        #[some B, some r, some c, some i, some hnp, some x, some v, some m]
      return some (mkApp v i, pf)
  return none

/-- Direct `MetaM` step for `(d.write a v).regs j` and concrete `(d.set i v).regs j`, avoiding
`SimpM` and `mkDecideProof` when register indices are concrete or syntactically equal. -/
private meta def reduceSetWriteRegs? (r s j : Expr) : MetaM (Option (Expr × Expr)) := do
  match_expr s with
  | Data.write r' x a v =>
    unless r' == r || (← isDefEq r' r) do return none
    return some (mkApp3 (mkConst ``Data.regs) r' x j,
      mkAppN (mkConst ``Data.write_regs_apply) #[r', x, a, v, j])
  | Data.set r' x i v =>
    unless r' == r || (← isDefEq r' r) do return none
    if let (some iv, some jv) := (← fastRegValue? r' i, ← fastRegValue? r j) then
      let finR := mkApp (mkConst ``Fin) r'
      if iv == jv then
        let eqP := mkApp3 (mkConst ``Eq [.succ .zero]) finR j i
        let h := mkOfDecideEqTrue eqP (mkApp3 (mkConst ``instDecidableEqFin) r' j i)
        return some (v, mkAppN (mkConst ``Data.set_regs_of_eq) #[r', x, i, j, h, v])
      else
        let h := mkFinNeProof r' finR j i
        return some (mkApp3 (mkConst ``Data.regs) r' x j,
          mkAppN (mkConst ``Data.set_regs_of_ne) #[r', x, i, j, h, v])
    let i ← instantiateMVars i
    let j ← instantiateMVars j
    if i == j then
      return some (v, mkAppN (mkConst ``Data.set_regs_of_eq) #[r', x, i, j, ← mkEqRefl i, v])
    return none
  | _ => return none

/-- Follow a single register (or bare `Fin`-fn) read `e` back through values, frames, `Data.set`,
`Data.write`, `Data.extend`, `Data.comap`, `Data.havoc`, and `let`-bindings. Returns
`some (cur, proof?)` when any step succeeded, or `none` if unchanged. -/
private meta def followRead (F : Facts) (stuck? : Option (IO.Ref Stuck))
    (cache? : Option (IO.Ref EvalCache)) (e : Expr) : MetaM (Option (Expr × Option Expr)) := do
  if let some ref := cache? then
    if stuck?.isNone then
      let c ← ref.get
      if let some hit := c.resolved[e]? then
        let lctx ← getLCtx
        match hit with
        | some (cur, pf?) =>
          if fvarsIn lctx cur && pf?.all (fvarsIn lctx) then
            return hit
        | none =>
          if lctx.numIndices == c.baseLCtx.numIndices then
            return none
  let mut cur := e
  let mut proof? : Option Expr := none
  let mut visited : Std.HashSet Expr := {}
  let mut changed := false
  let push (proof? : Option Expr) (h : Expr) : MetaM (Option Expr) := do
    match proof? with
    | none => return some h
    | some p => return some (← mkEqTrans p h)
  repeat
    let some (r, s, i) := read? cur | do
      if let some (r, v, i) ← finFnRead? cur then
        if !visited.contains v then
          visited := visited.insert v
          if let some (val, h) := F.values[(v, ← regKeyCached cache? r i)]? then
            proof? ← push proof? (← mkExpectedTypeHint h (← mkEq cur val))
            cur := val
            continue
      break
    if visited.contains s then break
    visited := visited.insert s
    if let some (v, h) := F.values[(s, ← regKeyCached cache? r i)]? then
      proof? ← push proof? (← mkExpectedTypeHint h (← mkEq cur v))
      cur := v
      continue
    if let some (rhs, h) ← reduceSetWriteRegs? r s i then
      proof? ← push proof? h
      cur := rhs
      continue
    let mut next? := none
    let mut failed := #[]
    for f in (F.frames.getD s #[]).reverse do
      match ← applyFrame f cur cache? with
      | .ok r =>
        next? := some r
        break
      | .error (some p) => if stuck?.isSome then failed := failed.push (f.name, p)
      | .error none => pure ()
    if let some (rhs, h) := next? then
      proof? ← push proof? h
      cur := rhs
      continue
    if s.isAppOfArity ``Data.extend 5 then
      let args := s.getAppArgs
      if let some (rhs, h) ← reduceExtendRegs? args[0]! args[1]! args[2]! args[3]! args[4]! i then
        proof? ← push proof? (← mkExpectedTypeHint h (← mkEq cur rhs))
        cur := rhs
        continue
    if s.isAppOfArity ``Data.comap 4 then
      let args := s.getAppArgs
      if let some (rhs, h) ← reduceComapRegs? args[0]! args[1]! args[2]! args[3]! i then
        proof? ← push proof? (← mkExpectedTypeHint h (← mkEq cur rhs))
        cur := rhs
        continue
    if s.isAppOfArity `Cslib.WordRAM.Data.havoc 6 then
      let args := s.getAppArgs
      if let some (rhs, h) ←
          reduceHavocRegs? args[0]! args[1]! args[2]! args[3]! args[4]! args[5]! i then
        proof? ← push proof? (← mkExpectedTypeHint h (← mkEq cur rhs))
        cur := rhs
        continue
    if let .fvar fv := s.getAppFn then
      if let some val ← fv.getValue? then
        let s' := (mkAppN val s.getAppArgs).headBeta
        cur := mkApp3 (mkConst ``Data.regs) r s' i
        changed := true
        continue
    if let some stuck := stuck? then
      stuck.modify fun st => if st.any (·.1 == cur) then st else st.push (cur, failed)
    break
  if proof?.isNone && !changed then
    if let some ref := cache? then
      if stuck?.isNone && !e.hasMVar then
        let c ← ref.get
        if (← getLCtx).numIndices == c.baseLCtx.numIndices && fvarsIn c.baseLCtx e then
          ref.modify fun c => { c with resolved := c.resolved.insert e none }
    return none
  let out := some (cur, proof?)
  if let some ref := cache? then
    if stuck?.isNone && !e.hasMVar && !cur.hasExprMVar && proof?.all (!·.hasExprMVar) then
      let c ← ref.get
      if fvarsIn c.baseLCtx e && fvarsIn c.baseLCtx cur && proof?.all (fvarsIn c.baseLCtx) then
        ref.modify fun c => { c with resolved := c.resolved.insert e out }
  return out

/-- Follow the read `e`, `s'.regs i`, back: to its value if a hypothesis states it, through
`Data.set`, `Data.write`, `Data.extend`, `Data.comap`, and `Data.havoc`, through a frame of the
state whose premises hold at `i`, and through the definition of a state introduced by `let`. A
state is visited once, so that frames in both directions between two states do not loop. -/
private meta def frameStep (F : Facts) (hasFinFn : Bool) (stuck? : Option (IO.Ref Stuck))
    (cache? : Option (IO.Ref EvalCache)) (e : Expr) : SimpM Simp.Step := do
  let isReg := (read? e).isSome
  let isFinFn ← if isReg || !hasFinFn then pure false else pure (← finFnRead? e).isSome
  unless isReg || isFinFn do return .continue
  let mut cur := e
  let mut proof? : Option Expr := none
  let mut changed := false
  let mut visited : Std.HashSet Expr := {}
  let push (proof? : Option Expr) (h : Expr) : MetaM (Option Expr) := do
    match proof? with
    | none => return some h
    | some p => return some (← mkEqTrans p h)
  repeat
    match ← followRead F stuck? cache? cur with
    | some (next, p?) =>
      if let some p := p? then
        proof? ← push proof? p
      cur := next
      changed := true
    | none => pure ()
    if let some (_, s', _) := read? cur then
      if (s'.isAppOf ``Data.set || s'.isAppOf ``Data.write) && !visited.contains s' then
        visited := visited.insert s'
        if let .visit stepRes ← WP.Exec.reduceRegsStep cur then
          proof? ← push proof? (← stepRes.getProof)
          cur := stepRes.expr
          changed := true
          continue
    break
  unless changed do return .continue
  let res : Simp.Result := { expr := cur, proof? }
  -- A value may itself read registers, as in `y.regs a = x.regs a + 1`.
  return if (read? cur).isSome || (cur.find? (read? · |>.isSome)).isSome == false then .done res
    else .visit res

private meta def frameSimpWithCtx (F : Facts) (ctx : Simp.Context) (stuck : IO.Ref Stuck)
    (cache? : Option (IO.Ref EvalCache)) (e : Expr) : MetaM Simp.Result := do
  let hasFinFn ← hasFinFnValues F
  return (← Simp.main e ctx (methods := { pre := frameStep F hasFinFn (some stuck) cache? })).1

/-- Rewrite the reads of registers in `e` along the frames. -/
meta def frameSimp (F : Facts) (stuck : IO.Ref Stuck) (e : Expr) : MetaM Simp.Result := do
  let ctx ← Simp.mkContext (config := { maxSteps := 20000 })
    (congrTheorems := ← getSimpCongrTheorems)
  frameSimpWithCtx F ctx stuck none e

/-- Split the goal into the components of conjunctions and `Prop`-valued structures. -/
meta partial def components (g : MVarId) : MetaM (Array MVarId) := g.withContext do
  let tgt ← whnfR (← instantiateMVars (← g.getType))
  let .const c _ := tgt.getAppFn | return #[g]
  let env ← getEnv
  unless c != ``Iff && isStructure env c && !isClass env c do return #[g]
  let some info := env.find? c | return #[g]
  unless info.type.getForallBody.isProp do return #[g]
  let some gs ← observing? g.constructor | return #[g]
  return (← gs.toArray.mapM components).flatten

/-- Whether `e` is a direct `Data.regs` read whose state and index contain no nested reads. -/
private meta def isSimpleRead (e : Expr) : Bool :=
  match read? e with
  | some (_, s, i) =>
    (s.find? (read? · |>.isSome)).isNone && (i.find? (read? · |>.isSome)).isNone
  | none => false

/-- Lazily create and cache the `Simp.Context` used when a goal needs full congruence rewriting. -/
private meta def getOrMkSimpCtx (ctxRef : IO.Ref (Option Simp.Context)) : MetaM Simp.Context := do
  if let some ctx ← ctxRef.get then return ctx
  let ctx ← Simp.mkContext (config := { maxSteps := 20000 })
    (congrTheorems := ← getSimpCongrTheorems)
  ctxRef.set (some ctx)
  return ctx

private meta def closeGoalLazy (F : Facts) (ctxRef : IO.Ref (Option Simp.Context))
    (stuck : IO.Ref Stuck) (cache? : Option (IO.Ref EvalCache)) (g : MVarId) :
    MetaM (Option Expr) := g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  -- Direct fast-path for top-level register equations `s.regs i = rhs` without `Simp.main`.
  if let some (_, lhs, rhs) := tgt.cleanupAnnotations.eq? then
    let lhsSimple := isSimpleRead lhs
    let rhsSimple := isSimpleRead rhs
    if (lhsSimple || rhsSimple) && !(← hasFinFnValues F) &&
        (lhsSimple || (lhs.find? (read? · |>.isSome)).isNone) &&
        (rhsSimple || (rhs.find? (read? · |>.isSome)).isNone) then
      let (lhs', pL?) ← if lhsSimple then
          match ← followRead F none cache? lhs with
          | some r => pure r
          | none => pure (lhs, none)
        else pure (lhs, none)
      let (rhs', pR?) ← if rhsSimple then
          match ← followRead F none cache? rhs with
          | some r => pure r
          | none => pure (rhs, none)
        else pure (rhs, none)
      let lhsStoppedAtUpdate := match read? lhs' with
        | some (_, s', _) =>
          s'.isAppOf ``Data.set || s'.isAppOf ``Data.write || s'.isAppOf ``Data.mk
        | none => false
      let rhsStoppedAtUpdate := match read? rhs' with
        | some (_, s', _) =>
          s'.isAppOf ``Data.set || s'.isAppOf ``Data.write || s'.isAppOf ``Data.mk
        | none => false
      let hasUnresolvedRead (e : Expr) : Bool :=
        if (read? e).isSome then !isSimpleRead e
        else (e.find? (read? · |>.isSome)).isSome
      let lhsHasNested := hasUnresolvedRead lhs'
      let rhsHasNested := hasUnresolvedRead rhs'
      if !lhsStoppedAtUpdate && !rhsStoppedAtUpdate && !lhsHasNested && !rhsHasNested then
        if ← isDefEq lhs' rhs' then
          let pf ← match pL?, pR? with
            | some pL, some pR => mkEqTrans pL (← mkEqSymm pR)
            | some pL, none => pure pL
            | none, some pR => mkEqSymm pR
            | none, none => mkEqRefl lhs'
          g.assign pf
          return none
        let tgt' ← mkEq lhs' rhs'
        if !tgt'.hasExprMVar then
          if let some h ← WP.Exec.assumption? tgt' then
            let pf ← match pL?, pR? with
              | some pL, some pR => mkEqTrans pL (← mkEqTrans h (← mkEqSymm pR))
              | some pL, none => mkEqTrans pL h
              | none, some pR => mkEqTrans h (← mkEqSymm pR)
              | none, none => pure h
            g.assign pf
            return none
  let ctx ← getOrMkSimpCtx ctxRef
  let res ← frameSimpWithCtx F ctx stuck cache? tgt
  let g' ← applySimpResultToTarget g tgt res
  let tgt' ← instantiateMVars (← g'.getType)
  -- The value may be left to be inferred, as in `exec_callee x (by regs_frame)`.
  if let some (_, a, b) := tgt'.cleanupAnnotations.eq? then
    if ← isDefEq a b then
      g'.assign (← mkEqRefl a)
      return none
  if !tgt'.hasExprMVar then
    if let some h ← WP.Exec.assumption? tgt' then
      g'.assign h
      return none
  return some tgt'

/-- Prove the equation `g` along the frames `F`, or return what is left of it. -/
meta def closeGoal (F : Facts) (stuck : IO.Ref Stuck) (g : MVarId) :
    MetaM (Option Expr) := g.withContext do
  let ctxRef ← IO.mkRef none
  closeGoalLazy F ctxRef stuck none g

/-- Attempt to close `g` with `regs_frame` (including `intros` and structure splitting).
Restores the state and returns `false` on failure. -/
meta def tryProve (g : MVarId) (facts? : Option Facts := none) : MetaM Bool := do
  let saved ← saveState
  let ok ← try
    let (_, g') ← g.intros
    g'.withContext do
      let facts ← match facts? with
        | some F => pure F
        | none => scanRegs
      let comps ← components g'
      let ctxRef ← IO.mkRef none
      let cache ← mkEvalCache
      let stuck ← IO.mkRef #[]
      for g'' in comps do
        if (← closeGoalLazy facts ctxRef stuck (some cache) g'').isSome then
          return false
      return true
  catch _ => return false
  unless ok do saved.restore
  return ok

/-- One-step `wram_exec *` pre-simproc: reduces a leaf register read `s.regs i` or memory read
`s.mem a` using local values, frames (including `Exec`/`ExecWithin.regs_eq`), `Data.extend`,
`Data.comap`, `Data.havoc`, and `s'.mem = s.mem` equations scanned from context. -/
private meta def autoReadPre (F : Facts) (cache? : Option (IO.Ref EvalCache)) (e : Expr) :
    SimpM Simp.Step := do
  if let some (_, s, _) := read? e then
    if s.isAppOf ``Data.set || s.isAppOf ``Data.write then
      return .continue
    let step ← frameStep F false none cache? e
    match step with
    | .done res => return .visit res
    | .visit res => return .visit res
    | .continue _ => return .continue
  if let some (r, s, a) := memRead? e then
    if let some (v, h) := F.memValues[(s, a)]? then
      return .visit { expr := v, proof? := some (← mkExpectedTypeHint h (← mkEq e v)) }
    if let some (sPrev, h) := F.memEqs[s]? then
      let pf ← mkCongrFun h a
      let rhs := mkApp3 (mkConst ``Data.mem) r sPrev a
      return .visit { expr := rhs, proof? := some (← mkExpectedTypeHint pf (← mkEq e rhs)) }
  return .continue

private meta def autoReadSimpWithCtx (F : Facts) (ctx : Simp.Context)
    (cache? : Option (IO.Ref EvalCache)) (e : Expr) : MetaM Simp.Result := do
  let hasRead := (e.find? fun t => (read? t).isSome || (memRead? t).isSome).isSome
  unless hasRead do return { expr := e }
  return (← Simp.main e ctx (methods := { pre := autoReadPre F cache? })).1

/-- Rewrite the leaf register and memory reads in `e` using `F` (register equations, frames,
`Exec`/`ExecWithin.regs_eq`, `Data.extend`/`Data.comap`/`Data.havoc`, `s'.mem = s.mem`, and
`s.mem a = v`). -/
meta def autoReadSimp (F : Facts) (e : Expr) : MetaM Simp.Result := do
  let hasRead := (e.find? fun t => (read? t).isSome || (memRead? t).isSome).isSome
  unless hasRead do return { expr := e }
  let ctx ← Simp.mkContext (config := { maxSteps := 20000 })
    (congrTheorems := ← getSimpCongrTheorems)
  return (← Simp.main e ctx (methods := { pre := autoReadPre F none })).1

end RegsFrame

/-- `wram_exec *` executes structured word-RAM code just like `wram_exec`, and additionally resolves
register reads (`s.regs i`), frames (`∀ i, ... → y.regs i = x.regs i`, `Exec`/`ExecWithin.regs_eq`),
bank views (`Data.extend`/`Data.comap`), `Data.havoc`, memory equalities (`y.mem = x.mem`), and
pointwise memory facts (`x.mem a = v`) from the local context automatically, so callers need not
list `[h0, h1, h2, ...]` by hand. -/
tactic_extension wramExec

@[tactic_alt wramExec]
syntax (name := wramExecStar) "wram_exec" "*" Lean.Parser.Tactic.optConfig
  (Lean.Parser.Tactic.discharger)?
  (" [" (Lean.Parser.Tactic.simpStar <|> Lean.Parser.Tactic.simpErase <|>
    Lean.Parser.Tactic.simpLemma),* "]")? : tactic

open Lean Meta Elab Tactic in
elab_rules : tactic
  | `(tactic| wram_exec * $cfg:optConfig $[$d?:discharger]? $[[$args,*]]?) => withMainContext do
    let mut split := true
    for item in cfg.raw[0].getArgs do
      match item[0] with
      | `(Lean.Parser.Tactic.negConfigItem| -split) => split := false
      | `(Lean.Parser.Tactic.posConfigItem| +split) => split := true
      | _ => throwErrorAt item "wram_exec*: unknown option; the only option is `-split`"
    let autoWram := wram.exec.autoWramOmega.get (← getOptions)
    let userDisch ← liftMacroM <| WP.Exec.dischOf d? autoWram
    let disch ← `(tactic| ($userDisch))
    let args := args.map (·.getElems.map (·.raw)) |>.getD #[]
    let facts ← RegsFrame.scan
    let autoCtx ← Simp.mkContext (config := { maxSteps := 20000 })
      (congrTheorems := ← getSimpCongrTheorems)
    let autoCache ← RegsFrame.mkEvalCache
    WP.Exec.withSimpContext userDisch args fun ctx simprocs simpDischarge => do
      let sideGoals ← IO.mkRef #[]
      let steps ← IO.mkRef 0
      let (g, eq, exact) ← WP.Exec.toWP (← getMainGoal)
      let cfg : WP.Exec.Config := {
        ctx, simprocs, simpDischarge, disch, sideGoals, steps, split
        extraSimp? := some (RegsFrame.autoReadSimpWithCtx facts autoCtx (some autoCache))
      }
      let mains ← WP.Exec.walk cfg g
      if (← cfg.steps.get) == 0 then
        let tgt ← instantiateMVars (← g.getType)
        throwError "wram_exec*: nothing to execute in{indentExpr tgt}\nThe program starts with a \
          loop, a random sample, an instruction without a rule or a program given by name. Apply \
          its specification with `WP.of_execWithin`, or name the program among the hints. A \
          program already named there has a definition that does not unfold, or starts with one \
          of these itself."
      let mains ← mains.filterMapM (WP.Exec.closeBound cfg eq exact)
      replaceMainGoal (mains ++ (← cfg.sideGoals.get)).toList

/-- `wram_simp *` simplifies reads of registers and memory like `wram_simp`, also resolving local
register facts, frames, `Data.extend`/`Data.comap`/`Data.havoc`, and `s'.mem = s.mem` chains
automatically. -/
tactic_extension wramSimp

@[tactic_alt wramSimp]
syntax (name := wramSimpStar) "wram_simp" "*" (Lean.Parser.Tactic.discharger)?
  (" [" (Lean.Parser.Tactic.simpStar <|> Lean.Parser.Tactic.simpErase <|>
    Lean.Parser.Tactic.simpLemma),* "]")? : tactic

open Lean Meta Elab Tactic in
elab_rules : tactic
  | `(tactic| wram_simp * $[$d?:discharger]? $[[$args,*]]?) => withMainContext do
    let args := args.map (·.getElems.map (·.raw)) |>.getD #[]
    let autoWram := wram.exec.autoWramOmega.get (← getOptions)
    let facts ← RegsFrame.scan
    let autoCtx ← Simp.mkContext (config := { maxSteps := 20000 })
      (congrTheorems := ← getSimpCongrTheorems)
    let autoCache ← RegsFrame.mkEvalCache
    WP.Exec.withSimpContext (← liftMacroM <| WP.Exec.dischOf d? autoWram) args
      fun ctx simprocs disch => do
        let g ← getMainGoal
        let tgt ← instantiateMVars (← g.getType)
        let r1 := (← Lean.Meta.simp tgt ctx simprocs (some disch)).1
        let g1 ← applySimpResultToTarget g tgt r1
        let tgt1 ← instantiateMVars (← g1.getType)
        let r2 ← RegsFrame.autoReadSimpWithCtx facts autoCtx (some autoCache) tgt1
        let g2 ← applySimpResultToTarget g1 tgt1 r2
        let tgt2 ← instantiateMVars (← g2.getType)
        let r3 := (← Lean.Meta.simp tgt2 ctx simprocs (some disch)).1
        let g3 ← applySimpResultToTarget g2 tgt2 r3
        if (← instantiateMVars (← g3.getType)).isTrue then
          g3.assign (mkConst ``True.intro)
          replaceMainGoal []
        else
          replaceMainGoal [g3]

/-- `regs_frame` proves a fact about the registers after a sequence of calls from the frames of the
calls: an equation such as `z.regs a = v`, a conjunction or `Prop`-valued structure of such
equations, such as `Parameters L H z`, or the frame `∀ i, i ≠ r → i ≠ r' → z.regs i = x.regs i` of
the sequence.

It follows each read `z.regs a` in the goal back to a hypothesis that states the value:

* through a frame among the hypotheses, `yf : ∀ i, i ≠ r → … → z.regs i = y.regs i`, whose
  premises hold at `a`: by evaluation when they have no free variables (a predicate introduced by
  `let` is unfolded first), otherwise by a hypothesis;
* through an execution `he : ExecWithin w c y z T` (or `Exec`, or any `J` with a lemma
  `J.regs_eq`), when the code `c` does not write `a`, decided in the kernel when `c` is closed and
  structurally when `c` contains parameters;
* through `Data.set`, `Data.write`, `Data.extend`, `Data.comap`, `Data.havoc`, and the definition
  of a state introduced by `let`;
* to the value given by `h : x.regs a = v`, or by a component of a conjunction or a field of a
  hypothesis `hx : Parameters L H x`.

When several frames of a state hold at `a`, the tactic follows the latest hypothesis among them and
does not return to the others. A value stated only at an intermediate state that this frame skips
is therefore not found, and the tactic fails with the error described below.

No hypothesis is named, and a value the goal leaves open is filled in, so that the facts a
specification asks for can be given as `exec_callee y (by regs_frame) (by regs_frame)`. When a
read cannot be followed to the stated value, the error shows the equation that is left and, for
each frame of the state it stopped at, the premise that does not hold at the register. -/
syntax (name := regsFrame) "regs_frame" : tactic

open Lean Meta Elab Tactic in
elab_rules : tactic
  | `(tactic| regs_frame) => withMainContext do
    let (_, g) ← (← getMainGoal).intros
    g.withContext do
      let facts ← RegsFrame.scanRegs
      let comps ← RegsFrame.components g
      let ctxRef ← IO.mkRef none
      let cache ← RegsFrame.mkEvalCache
      let stuck ← IO.mkRef #[]
      let mut failures : Array (Expr × Expr) := #[]
      for g in comps do
        let tgt ← g.getType
        if let some left ← RegsFrame.closeGoalLazy facts ctxRef stuck (some cache) g then
          failures := failures.push (tgt, left)
      unless failures.isEmpty do
        let mut msg := m!"regs_frame: could not prove"
        for (tgt, left) in failures do
          msg := msg ++ indentExpr tgt
          unless left == tgt do
            msg := msg ++ m!"\nFollowing the frames leaves{indentExpr left}"
          for (e, failed) in ← stuck.get do
            unless (left.find? (· == e)).isSome do continue
            if failed.isEmpty then
              msg := msg ++ m!"\nNo hypothesis gives `{e}` or a frame of its state."
            for (f, p) in failed do
              msg := msg ++ m!"\n`{f}` does not give `{e}`: it needs{indentExpr p}"
        throwError msg
      replaceMainGoal []

end Cslib.WordRAM

end
