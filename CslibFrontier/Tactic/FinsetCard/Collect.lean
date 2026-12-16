/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public meta import CslibFrontier.Tactic.FinsetCard.Kernel
public meta import Lean.Elab.Tactic

/-!
# Expression parsing and hypothesis harvesting for `finset_card`

Meta-level helpers for `CslibFrontier.Tactic.FinsetCard`: carrier recognition, structured
`let`-binding peeling, `SetExpr` parsing and reflection, `Finset.map`/`Finset.image` bridge
scanning, cardinality subterm collection, hypothesis harvesting, and `Finset.filter` fiber
recognition.
-/

public meta section

namespace Cslib.Tactic.FinsetCard

open Lean Meta Elab Tactic

/-- Hard upper bound on atomic finsets per carrier type (`2 ^ 5 = 32` Venn cells). -/
def maxAtoms : ℕ := 5

/-- Meta-phase evaluator mirroring `FinsetCard.SetExpr.evalBool`. -/
def evalBoolMeta : FinsetCard.SetExpr → List Bool → Bool
  | .empty, _ => false
  | .top, _ => true
  | .atom i, bs => bs.getD i false
  | .union a b, bs => evalBoolMeta a bs || evalBoolMeta b bs
  | .inter a b, bs => evalBoolMeta a bs && evalBoolMeta b bs
  | .sdiff a b, bs => evalBoolMeta a bs && !evalBoolMeta b bs

/-- Extract `α` when `ty` is syntactically `Finset α`. -/
def finsetCarrier? (ty : Expr) : Option (Expr × Level) :=
  let ty := ty.cleanupAnnotations
  if ty.isAppOfArity ``Finset 1 then
    match ty.getAppFn with
    | .const _ [u] => some (ty.appArg!, u)
    | _ => none
  else none

/-- Check whether `e` is a compound Boolean or structural `Finset` constructor worth peeking
through a local `let`/`set` binding. -/
private def isStructuredFinsetVal (e : Expr) : Bool :=
  let e := e.cleanupAnnotations
  match e.getAppFn.constName? with
  | some n =>
    n == ``EmptyCollection.emptyCollection || n == ``Bot.bot ||
    n == ``Finset.univ || n == ``Top.top ||
    n == ``Max.max || n == ``Union.union ||
    n == ``Min.min || n == ``Inter.inter ||
    n == ``SDiff.sdiff || n == ``Compl.compl ||
    n == ``Insert.insert || n == ``Finset.erase || n == ``Singleton.singleton ||
    n == ``Finset.filter || n == ``Finset.map || n == ``Finset.image
  | none => false

/-- Peel structure projections and local `let`/`set` bindings (including applied `let`-bound
functions) whose value is a compound or structural `Finset` expression defeq to `e`. -/
partial def peekFinsetLet (e : Expr) (fuel : ℕ := 8) : MetaM Expr := do
  if fuel == 0 then return e
  let e' := e.cleanupAnnotations
  if e'.isProj then
    let red ← whnfCore e'
    if red != e' then
      return ← peekFinsetLet red (fuel - 1)
  if let .fvar id := e'.getAppFn then
    if let some val ← id.getValue? then
      let val := (← instantiateMVars val).beta e'.getAppArgs
      if isStructuredFinsetVal val then
        return ← peekFinsetLet val (fuel - 1)
  return e

/-- Relational fact over `Finset α` harvested from the local context. -/
inductive SetRelFact
  | subset (s t pf : Expr)
  | disjoint (s t pf : Expr)
  | notDisjoint (s t pf : Expr)
  | eq (s t pf : Expr)
  | ne (s t pf : Expr)

/-- Membership or point-disequality fact over `α` harvested from the local context. -/
inductive PointFact
  | mem (x s pf : Expr)
  | notMem (x s pf : Expr)
  | ne (x y pf : Expr)

/-- Collected BAPA problem data for one carrier type `α`. -/
structure CarrierData where
  /-- Carrier type `α`. -/
  α : Expr
  /-- Universe level of `α`. -/
  u : Level
  /-- `Finset α` terms appearing inside `Finset.card`. -/
  cardTerms : Array Expr := #[]
  /-- `Fintype.card α` terms paired with their `Fintype α` instances. -/
  fintypeCards : Array (Expr × Expr) := #[]
  /-- Set-relation facts over `Finset α`. -/
  setRels : Array SetRelFact := #[]
  /-- Point membership and disequality facts over `α`. -/
  pointFacts : Array PointFact := #[]

instance : Inhabited CarrierData :=
  ⟨⟨default, .zero, #[], #[], #[], #[]⟩⟩

/-- Find an existing carrier entry definitionally equal to `α` at reducible transparency, or append
a fresh `CarrierData` entry. -/
def findOrInsertCarrier (carriers : Array CarrierData) (α : Expr) (u : Level) :
    MetaM (Array CarrierData × ℕ) := do
  for i in [:carriers.size] do
    if ← withReducible (isDefEq carriers[i]!.α α) then
      return (carriers, i)
  return (carriers.push { α, u }, carriers.size)

/-- Push `e` onto `arr` if not already structurally present. -/
def pushUniqueExpr (arr : Array Expr) (e : Expr) : Array Expr :=
  if arr.any (· == e) then arr else arr.push e

/-- Construct `{x} : Finset α`. -/
def mkSingletonFinset (α : Expr) (u : Level) (x : Expr) : Expr :=
  mkApp4 (mkConst ``Singleton.singleton [u, u]) α (mkApp (mkConst ``Finset [u]) α)
    (mkApp (mkConst ``Finset.instSingleton [u]) α) x

/-- Look up an exact proof of `prop` (or symmetric `=`, `≠`) in the local context. -/
private def findExactLocal? (prop : Expr) : MetaM (Option Expr) := do
  let prop ← instantiateMVars prop
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if ← withReducible (isDefEq t prop) then return some d.toExpr
  if prop.isAppOfArity ``Ne 3 then
    let args := prop.getAppArgs
    let sym := mkApp3 prop.getAppFn args[0]! args[2]! args[1]!
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if ← withReducible (isDefEq (← instantiateMVars d.type) sym) then
        return some (← mkAppM ``Ne.symm #[d.toExpr])
    let notEq1 := mkApp (mkConst ``Not) (mkApp3 (mkConst ``Eq prop.getAppFn.constLevels!)
      args[0]! args[1]! args[2]!)
    let notEq2 := mkApp (mkConst ``Not) (mkApp3 (mkConst ``Eq prop.getAppFn.constLevels!)
      args[0]! args[2]! args[1]!)
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if ← withReducible (isDefEq t notEq1) then return some d.toExpr
      if ← withReducible (isDefEq t notEq2) then return some (← mkAppM ``Ne.symm #[d.toExpr])
  return none

/-- Prove `v₁ ≠ v₂` cheaply via local hypothesis lookup, `decide` on ground terms, or a bounded
`omega` probe on `Nat`/`Int`/`Fin`. -/
def proveNeFast? (β v₁ v₂ : Expr) : MetaM (Option Expr) := do
  if v₁ == v₂ then return none
  let neProp ← mkAppOptM ``Ne #[some β, some v₁, some v₂]
  if let some h ← findExactLocal? neProp then return some h
  if !neProp.hasFVar && !neProp.hasMVar then
    let saved ← saveState
    try return some (← mkDecideProof neProp) catch _ => saved.restore
  let βc := β.cleanupAnnotations
  if βc.isConstOf ``Nat || βc.isConstOf ``Int || βc.isAppOfArity ``Fin 1 then
    let hyps ← (← getLCtx).foldlM (init := #[]) fun acc d => do
      if d.isImplementationDetail then return acc
      if ← isProp d.type then return acc.push d.toExpr else return acc
    let saved ← saveState
    let attempt : MetaM (Option Expr) :=
      withCurrHeartbeats <|
        withTheReader Core.Context (fun c => { c with maxHeartbeats := 50000 }) do
          let g ← mkFreshExprSyntheticOpaqueMVar neProp
          let some g' ← g.mvarId!.falseOrByContra | return none
          let ok ← g'.withContext do
            let some neg := (← getLCtx).lastDecl | return false
            Lean.Elab.Tactic.Omega.omega (neg.toExpr :: hyps.toList) g'
            return true
          if ok then return some (← instantiateMVars g) else return none
    return ← tryCatchRuntimeEx attempt fun _ => do saved.restore; return none
  return none

/-- Build the exact `Nat` expression to which `FinsetCard.vennSum f U atoms` iota-reduces. -/
def mkVennSumExpr (α : Expr) (u : Level) (decEq : Expr)
    (evalFn : List Bool → Bool) (U : Expr) : List Expr → Expr
  | [] =>
    if evalFn [] then mkApp2 (mkConst ``Finset.card [u]) α U
    else mkNatLit 0
  | A :: rest =>
    let finsetTy := mkApp (mkConst ``Finset [u]) α
    let sdiffUA := mkApp4 (mkConst ``SDiff.sdiff [u]) finsetTy
      (mkApp2 (mkConst ``Finset.instSDiff [u]) α decEq) U A
    let interUA := mkApp4 (mkConst ``Min.min [u]) finsetTy
      (mkApp2 (mkConst ``Finset.instMin [u]) α decEq) U A
    mkNatAdd
      (mkVennSumExpr α u decEq (fun bs => evalFn (false :: bs)) sdiffUA rest)
      (mkVennSumExpr α u decEq (fun bs => evalFn (true :: bs)) interUA rest)

/-- Build a Lean `Expr` representing a `FinsetCard.SetExpr` value. -/
def reflectSetExpr : FinsetCard.SetExpr → Expr
  | .empty => mkConst ``FinsetCard.SetExpr.empty
  | .top => mkConst ``FinsetCard.SetExpr.top
  | .atom i => mkApp (mkConst ``FinsetCard.SetExpr.atom) (mkNatLit i)
  | .union a b => mkApp2 (mkConst ``FinsetCard.SetExpr.union) (reflectSetExpr a) (reflectSetExpr b)
  | .inter a b => mkApp2 (mkConst ``FinsetCard.SetExpr.inter) (reflectSetExpr a) (reflectSetExpr b)
  | .sdiff a b => mkApp2 (mkConst ``FinsetCard.SetExpr.sdiff) (reflectSetExpr a) (reflectSetExpr b)

/-- Build a Lean `List (Finset α)` expression from `atoms`. -/
def mkFinsetListExpr (α : Expr) (u : Level) (atoms : List Expr) : Expr :=
  let elemTy := mkApp (mkConst ``Finset [u]) α
  atoms.foldr (fun a acc => mkApp3 (mkConst ``List.cons [u]) elemTy a acc)
    (mkApp (mkConst ``List.nil [u]) elemTy)

/-- Parse a `Finset α` expression into `(se : SetExpr, eqProof? : Option Expr)` where `eqProof?`
proves `rawS = se.denote U atoms` (`none` means definitionally equal). When `allowNewAtoms` is
`false`, refuses to allocate new atoms. When `matchAtomsFirst` is `true`, matches explicit scoped
atoms before peeking `let` bindings or splitting Boolean operations. -/
partial def parseSetExpr (α : Expr) (u : Level) (decEq : Expr) (fintype? : Option Expr)
    (allowNewAtoms : Bool) (atomsRef : IO.Ref (Array Expr)) (s : Expr)
    (matchAtomsFirst : Bool := false) :
    MetaM (Option (FinsetCard.SetExpr × Option Expr)) := do
  if matchAtomsFirst then
    let atoms ← atomsRef.get
    for i in [:atoms.size] do
      if atoms[i]! == s || (← withReducible (isDefEq atoms[i]! s)) then
        return some (.atom i, none)
  let sPeel ← peekFinsetLet s
  let sClean := sPeel.cleanupAnnotations
  let fn := sClean.getAppFn
  let args := sClean.getAppArgs
  if (fn.isConstOf ``EmptyCollection.emptyCollection || fn.isConstOf ``Bot.bot) &&
      args.size == 2 then
    return some (.empty, none)
  if fn.isConstOf ``Finset.univ && args.size == 2 then
    if let some ft := fintype? then
      let rawFt := args[1]!
      let pf? ← if ← isDefEq rawFt ft then pure none else
        some <$> mkAppOptM ``FinsetCard.univ_eq #[some α, some rawFt, some ft]
      return some (.top, pf?)
  let parseBinOp (ctor : FinsetCard.SetExpr → FinsetCard.SetExpr → FinsetCard.SetExpr)
      (instName thmName : Name) : MetaM (Option (FinsetCard.SetExpr × Option Expr)) := do
    let rawInst := args[1]!; let s₁ := args[2]!; let s₂ := args[3]!
    let some (e₁, p₁?) ← parseSetExpr α u decEq fintype? allowNewAtoms atomsRef s₁ matchAtomsFirst
      | return none
    let some (e₂, p₂?) ← parseSetExpr α u decEq fintype? allowNewAtoms atomsRef s₂ matchAtomsFirst
      | return none
    if p₁?.isNone && p₂?.isNone &&
        (← isDefEq rawInst (mkApp2 (mkConst instName [u]) α decEq)) then
      return some (ctor e₁ e₂, none)
    let d₁ := if rawInst.getAppNumArgs ≥ 2 then rawInst.appArg! else decEq
    let p₁ ← match p₁? with | some p => pure p | none => mkEqRefl s₁
    let p₂ ← match p₂? with | some p => pure p | none => mkEqRefl s₂
    let pf ← mkAppOptM thmName
      #[some α, some d₁, some decEq, some s₁, some s₂, none, none, some p₁, some p₂]
    return some (ctor e₁ e₂, some pf)
  if (fn.isConstOf ``Max.max || fn.isConstOf ``Union.union) && args.size == 4 then
    return ← parseBinOp .union ``Finset.instMax ``FinsetCard.union_eq_of_eq
  if (fn.isConstOf ``Min.min || fn.isConstOf ``Inter.inter) && args.size == 4 then
    return ← parseBinOp .inter ``Finset.instMin ``FinsetCard.inter_eq_of_eq
  if fn.isConstOf ``SDiff.sdiff && args.size == 4 then
    return ← parseBinOp .sdiff ``Finset.instSDiff ``FinsetCard.sdiff_eq_of_eq
  if fn.isConstOf ``Compl.compl && args.size == 3 then
    if let some ft := fintype? then
      let s₁ := args[2]!
      let some (e₁, p₁?) ← parseSetExpr α u decEq fintype? allowNewAtoms atomsRef s₁ matchAtomsFirst
        | return none
      let baArgs := args[1]!.appArg!.getAppArgs
      if baArgs.size == 3 then
        let p₁ ← match p₁? with | some p => pure p | none => mkEqRefl s₁
        let pf ← mkAppOptM ``FinsetCard.compl_eq_sdiff_univ_of_eq
          #[some α, some baArgs[1]!, some ft, some baArgs[2]!, some decEq, some s₁, none, some p₁]
        return some (.sdiff .top e₁, some pf)
  if fn.isConstOf ``Insert.insert && args.size == 5 then
    let rawInsInst := args[2]!; let x := args[3]!; let s₁ := args[4]!
    let sing := mkSingletonFinset α u x
    let some (eSing, _) ←
        parseSetExpr α u decEq fintype? allowNewAtoms atomsRef sing matchAtomsFirst
      | return none
    let some (e₁, p₁?) ← parseSetExpr α u decEq fintype? allowNewAtoms atomsRef s₁ matchAtomsFirst
      | return none
    let d₁ := if rawInsInst.getAppNumArgs ≥ 2 then rawInsInst.appArg! else decEq
    let p₁ ← match p₁? with | some p => pure p | none => mkEqRefl s₁
    let pf ← mkAppOptM ``FinsetCard.insert_eq_union_of_eq
      #[some α, some d₁, some decEq, some x, some s₁, none, some p₁]
    return some (.union eSing e₁, some pf)
  if fn.isConstOf ``Finset.erase && args.size == 4 then
    let d₁ := args[1]!; let s₁ := args[2]!; let x := args[3]!
    let sing := mkSingletonFinset α u x
    let some (eSing, _) ←
        parseSetExpr α u decEq fintype? allowNewAtoms atomsRef sing matchAtomsFirst
      | return none
    let some (e₁, p₁?) ← parseSetExpr α u decEq fintype? allowNewAtoms atomsRef s₁ matchAtomsFirst
      | return none
    let p₁ ← match p₁? with | some p => pure p | none => mkEqRefl s₁
    let pf ← mkAppOptM ``FinsetCard.erase_eq_sdiff_of_eq
      #[some α, some d₁, some decEq, some s₁, none, some x, some p₁]
    return some (.sdiff e₁ eSing, some pf)
  let atoms ← atomsRef.get
  for i in [:atoms.size] do
    if atoms[i]! == sPeel || (← withReducible (isDefEq atoms[i]! sPeel)) then
      return some (.atom i, none)
  if !allowNewAtoms then return none
  atomsRef.set (atoms.push sPeel)
  return some (.atom atoms.size, none)

/-- Recursively scan a `Finset` expression `s` for `Finset.map` and `Finset.image` leaves, linking
their cardinalities across carriers. -/
partial def scanSetExprForMapImg (s : Expr)
    (ref : IO.Ref (Array CarrierData)) (mapImgRef : IO.Ref (Array (Expr × Expr))) :
    MetaM Unit := do
  let sPeel ← peekFinsetLet s
  let sc := sPeel.cleanupAnnotations
  let sFn := sc.getAppFn
  let sArgs := sc.getAppArgs
  if (sFn.isConstOf ``Max.max || sFn.isConstOf ``Union.union ||
      sFn.isConstOf ``Min.min || sFn.isConstOf ``Inter.inter ||
      sFn.isConstOf ``SDiff.sdiff) && sArgs.size == 4 then
    scanSetExprForMapImg sArgs[2]! ref mapImgRef
    scanSetExprForMapImg sArgs[3]! ref mapImgRef
  else if sFn.isConstOf ``Compl.compl && sArgs.size == 3 then
    scanSetExprForMapImg sArgs[2]! ref mapImgRef
  else if sFn.isConstOf ``Insert.insert && sArgs.size == 5 then
    scanSetExprForMapImg sArgs[4]! ref mapImgRef
  else if sFn.isConstOf ``Finset.erase && sArgs.size == 4 then
    scanSetExprForMapImg sArgs[2]! ref mapImgRef
  else if sFn.isConstOf ``Finset.map && sArgs.size == 4 then
    let αSrc := sArgs[0]!; let αDst := sArgs[1]!
    let uSrc := sFn.constLevels![0]!; let uDst := sFn.constLevels![1]!
    let src := sArgs[3]!
    let pf := mkApp4 (mkConst ``Finset.card_map sFn.constLevels!) αSrc αDst src sArgs[2]!
    let cur ← mapImgRef.get
    unless cur.any (fun (x, _) => x == sPeel) do
      mapImgRef.set (cur.push (sPeel, pf))
    let (cs₁, i₁) ← findOrInsertCarrier (← ref.get) αDst uDst
    ref.set (cs₁.set! i₁ { cs₁[i₁]! with cardTerms := pushUniqueExpr cs₁[i₁]!.cardTerms sPeel })
    let (cs₂, i₂) ← findOrInsertCarrier (← ref.get) αSrc uSrc
    ref.set (cs₂.set! i₂ { cs₂[i₂]! with cardTerms := pushUniqueExpr cs₂[i₂]!.cardTerms src })
    scanSetExprForMapImg src ref mapImgRef
  else if sFn.isConstOf ``Finset.image && sArgs.size == 5 then
    let αSrc := sArgs[0]!; let αDst := sArgs[1]!
    let uSrc := sFn.constLevels![0]!; let uDst := sFn.constLevels![1]!
    let decDst := sArgs[2]!; let f := sArgs[3]!; let src := sArgs[4]!
    let injTy ← mkAppOptM ``Function.Injective #[some αSrc, some αDst, some f]
    let pf := match ← findExactLocal? injTy with
      | some hinj =>
        mkApp6 (mkConst ``Finset.card_image_of_injective sFn.constLevels!)
          αSrc αDst f decDst src hinj
      | none =>
        mkApp5 (mkConst ``Finset.card_image_le sFn.constLevels!)
          αSrc αDst src f decDst
    let cur ← mapImgRef.get
    unless cur.any (fun (x, _) => x == sPeel) do
      mapImgRef.set (cur.push (sPeel, pf))
    let (cs₁, i₁) ← findOrInsertCarrier (← ref.get) αDst uDst
    ref.set (cs₁.set! i₁ { cs₁[i₁]! with cardTerms := pushUniqueExpr cs₁[i₁]!.cardTerms sPeel })
    let (cs₂, i₂) ← findOrInsertCarrier (← ref.get) αSrc uSrc
    ref.set (cs₂.set! i₂ { cs₂[i₂]! with cardTerms := pushUniqueExpr cs₂[i₂]!.cardTerms src })
    scanSetExprForMapImg src ref mapImgRef

/-- Collect all closed `Finset.card s` and `Fintype.card α` subterms appearing inside `e`
without opening universal quantifiers or lambdas. -/
private partial def collectCardSubterms (e : Expr)
    (ref : IO.Ref (Array CarrierData)) (mapImgRef : IO.Ref (Array (Expr × Expr))) :
    MetaM Unit := do
  let rec visit (sub : Expr) : MetaM Unit := do
    if sub.hasLooseBVars then return
    let fn := sub.getAppFn
    let args := sub.getAppArgs
    if fn.isConstOf ``Finset.card && args.size == 2 then
      let α := args[0]!; let u := fn.constLevels![0]!; let s := args[1]!
      let (cs, idx) ← findOrInsertCarrier (← ref.get) α u
      let cd := cs[idx]!
      ref.set (cs.set! idx { cd with cardTerms := pushUniqueExpr cd.cardTerms s })
      scanSetExprForMapImg s ref mapImgRef
    else if fn.isConstOf ``Fintype.card && args.size == 2 then
      let α := args[0]!; let u := fn.constLevels![0]!; let ft := args[1]!
      let (cs, idx) ← findOrInsertCarrier (← ref.get) α u
      let cd := cs[idx]!
      let cd' := if cd.fintypeCards.any (fun (x, _) => x == sub) then cd
        else { cd with fintypeCards := cd.fintypeCards.push (sub, ft) }
      ref.set (cs.set! idx cd')
    match sub with
    | .app f a => visit f; visit a
    | .letE _ t v b _ => visit t; visit v; if !b.hasLooseBVars then visit b
    | .forallE _ d b _ => visit d; if !b.hasLooseBVars then visit b
    | .mdata _ inner => visit inner
    | .proj _ _ inner => visit inner
    | _ => pure ()
  visit e

/-- Harvest relational `Finset` and point facts from a hypothesis `(ty, pf)`. -/
partial def harvestHyp (ty pf : Expr)
    (ref : IO.Ref (Array CarrierData)) (mapImgRef : IO.Ref (Array (Expr × Expr)))
    (depth : ℕ := 8) : MetaM Unit := do
  let ty ← instantiateMVars ty
  collectCardSubterms ty ref mapImgRef
  let t := ty.cleanupAnnotations
  if depth > 0 && t.isAppOfArity ``And 2 then
    let args := t.getAppArgs
    harvestHyp args[0]! (← mkAppM ``And.left #[pf]) ref mapImgRef (depth - 1)
    harvestHyp args[1]! (← mkAppM ``And.right #[pf]) ref mapImgRef (depth - 1)
    return
  let addRel (α : Expr) (u : Level) (r : SetRelFact) : MetaM Unit := do
    let (cs, idx) ← findOrInsertCarrier (← ref.get) α u
    let cd := cs[idx]!
    ref.set (cs.set! idx { cd with setRels := cd.setRels.push r })
    let (s, dst) := match r with
      | .subset a b _ | .disjoint a b _ | .notDisjoint a b _ | .eq a b _ | .ne a b _ => (a, b)
    scanSetExprForMapImg s ref mapImgRef
    scanSetExprForMapImg dst ref mapImgRef
  let addPt (α : Expr) (u : Level) (p : PointFact) : MetaM Unit := do
    let (cs, idx) ← findOrInsertCarrier (← ref.get) α u
    let cd := cs[idx]!
    ref.set (cs.set! idx { cd with pointFacts := cd.pointFacts.push p })
  if t.isAppOfArity ``Not 1 then
    let inner := t.appArg!.cleanupAnnotations
    let fn := inner.getAppFn
    let args := inner.getAppArgs
    if fn.isConstOf ``Disjoint && args.size == 5 then
      if let some (α, u) := finsetCarrier? args[0]! then
        addRel α u (.notDisjoint args[3]! args[4]! pf); return
    if fn.isConstOf ``Eq && args.size == 3 then
      if let some (α, u) := finsetCarrier? args[0]! then
        addRel α u (.ne args[1]! args[2]! pf); return
      if let .sort (.succ u) ← whnf (← inferType args[0]!) then
        if !(← isProp args[0]!) && !args[0]!.cleanupAnnotations.isConstOf ``Nat &&
            !args[0]!.cleanupAnnotations.isConstOf ``Int then
          addPt args[0]! u (.ne args[1]! args[2]! pf); return
    if fn.isConstOf ``Membership.mem && args.size == 5 then
      if let some (α, u) := finsetCarrier? args[1]! then
        addPt α u (.notMem args[4]! args[3]! pf); return
    return
  let fn := t.getAppFn
  let args := t.getAppArgs
  if (fn.isConstOf ``LE.le || fn.isConstOf ``HasSubset.Subset) && args.size == 4 then
    if let some (α, u) := finsetCarrier? args[0]! then
      addRel α u (.subset args[2]! args[3]! pf); return
  if fn.isConstOf ``Disjoint && args.size == 5 then
    if let some (α, u) := finsetCarrier? args[0]! then
      addRel α u (.disjoint args[3]! args[4]! pf); return
  if fn.isConstOf ``Finset.Nonempty && args.size == 2 && depth > 0 then
    let α := args[0]!; let u := fn.constLevels![0]!; let s := args[1]!
    let neEmpPf ← mkAppOptM ``Iff.mpr
      #[none, none, some (mkApp2 (mkConst ``Finset.ne_empty_iff_nonempty [u]) α s), some pf]
    harvestHyp (← inferType neEmpPf) neEmpPf ref mapImgRef (depth - 1); return
  if fn.isConstOf ``Membership.mem && args.size == 5 then
    if let some (α, u) := finsetCarrier? args[1]! then
      addPt α u (.mem args[4]! args[3]! pf); return
  if fn.isConstOf ``Eq && args.size == 3 then
    if let some (α, u) := finsetCarrier? args[0]! then
      addRel α u (.eq args[1]! args[2]! pf); return
  if fn.isConstOf ``Ne && args.size == 3 then
    if let some (α, u) := finsetCarrier? args[0]! then
      addRel α u (.ne args[1]! args[2]! pf); return
    if let .sort (.succ u) ← whnf (← inferType args[0]!) then
      if !(← isProp args[0]!) && !args[0]!.cleanupAnnotations.isConstOf ``Nat &&
          !args[0]!.cleanupAnnotations.isConstOf ``Int then
        addPt args[0]! u (.ne args[1]! args[2]! pf); return

/-- Check whether `s` contains `{x}`, `insert x _`, or `_.erase x` for element `x`. -/
partial def collectExplicitSingletonPts (α : Expr) (s : Expr)
    (pts : IO.Ref (Array Expr)) : MetaM Unit := do
  let sPeel ← peekFinsetLet s
  let sc := sPeel.cleanupAnnotations
  let fn := sc.getAppFn
  let args := sc.getAppArgs
  if (fn.isConstOf ``Max.max || fn.isConstOf ``Union.union ||
      fn.isConstOf ``Min.min || fn.isConstOf ``Inter.inter ||
      fn.isConstOf ``SDiff.sdiff) && args.size == 4 then
    collectExplicitSingletonPts α args[2]! pts
    collectExplicitSingletonPts α args[3]! pts
  else if fn.isConstOf ``Compl.compl && args.size == 3 then
    collectExplicitSingletonPts α args[2]! pts
  else if fn.isConstOf ``Insert.insert && args.size == 5 then
    pts.modify (pushUniqueExpr · args[3]!)
    collectExplicitSingletonPts α args[4]! pts
  else if fn.isConstOf ``Finset.erase && args.size == 4 then
    pts.modify (pushUniqueExpr · args[3]!)
    collectExplicitSingletonPts α args[2]! pts
  else if fn.isConstOf ``Singleton.singleton && args.size == 4 then
    if ← withReducible (isDefEq args[0]! α) then
      pts.modify (pushUniqueExpr · args[3]!)

/-- Extract `(β, f, v)` when `p` has the shape `fun x => f x = v` (`v` independent of `x`). -/
def matchFiberPred? (α p : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  withLocalDeclD `x α fun x => do
    let body := (p.beta #[x]).cleanupAnnotations
    if body.isAppOfArity ``Eq 3 then
      let args := body.getAppArgs
      if !args[2]!.containsFVar x.fvarId! then
        return some (args[0]!, ← mkLambdaFVars #[x] args[1]!, args[2]!)
    return none

end Cslib.Tactic.FinsetCard

end
