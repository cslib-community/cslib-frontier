/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Semantics
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Tactic.SuppCases.Init
public meta import Lean.Elab.Tactic.RCases
public meta import Lean.Elab.Tactic.Simp

/-!
# Inverting a support membership

A proof about a probabilistic program often starts from a hypothesis `h : x ∈ m.support` and
needs the intermediate results that produced `x`: for `m = p >>= f`, some `a ∈ p.support` with
`x ∈ (f a).support`, and so on through every `bind`, `map` and `pure` of the program. Written by
hand, each layer is one `obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h`, or its
`OracleComp.supportWith` counterpart, and each returned value one more `cases` on an equation.

The simp set `supp_norm` does the rewriting, and `supp_cases h` does it and destructures the
result. The set covers `PMF` and the possible results `OracleComp.supportWith` of oracle
programs, including `OracleComp.support` and `ProbComp`. Membership in the support of

* `p >>= f`, `PFunctor.FreeM.bind p f`, `PMF.bind p f`:
  `∃ a, a ∈ p.support ∧ x ∈ (f a).support`;
* `f <$> p`, `PFunctor.FreeM.map f p`, `PMF.map f p`:
  `∃ a, a ∈ p.support ∧ f a = x`;
* `pure a`, `PMF.pure a`: `x = a`;
* `if c then p else q`: `c ∧ x ∈ p.support ∨ ¬c ∧ x ∈ q.support`;
* `if h : c then p h else q h` of `PMF`s:
  `(∃ h, x ∈ (p h).support) ∨ ∃ h, x ∈ (q h).support`, keeping the condition proof that the
  selected branch uses (a dependent `if` of oracle programs is not rewritten);
* a uniform draw (`ProbComp.unifFin`, `ProbComp.uniform`, `PMF.uniformOfFintype`) or a query
  answered from `Set.univ`: `True`, so the drawn value has no membership hypothesis;
* the law `ProbComp.eval m` of a program: as for `m`, through `PMF.bind`, `PMF.map` and
  `PMF.pure`.

The set then substitutes a returned value into the rest of a sequence (`exists_eq_left`) and
splits an equation of pairs into equations of their components (`Prod.mk.injEq`). The order of
the existentials is the order of the program, so `rcases` patterns follow its binds.

## Main definitions

* `supp_cases h`: rewrite `h` with `supp_norm` and destructure the result completely,
  substituting every equation one of whose sides is a local variable.
* `supp_cases h with pat`: rewrite `h` with `supp_norm` and destructure it with the `rcases`
  pattern `pat`.

## Support normalization lemmas

* `Cslib.Probability.PMF.mem_support_ite_iff`, `Cslib.Probability.PMF.mem_support_dite_iff`,
  `Cslib.OracleComp.mem_supportWith_ite_iff`: membership in the support of a conditional, as a
  disjunction over the condition.
-/

public section

namespace Cslib

/-- A value is in the support of a conditional distribution iff it is in the support of the branch
the condition selects. -/
theorem Probability.PMF.mem_support_ite_iff {α : Type*} (c : Prop) [Decidable c] (p q : PMF α)
    (x : α) : x ∈ (if c then p else q).support ↔ c ∧ x ∈ p.support ∨ ¬c ∧ x ∈ q.support := by
  by_cases hc : c <;> simp [hc]

/-- Support membership in a dependent conditional keeps the proof selecting its branch. -/
theorem Probability.PMF.mem_support_dite_iff {α : Type*} (c : Prop) [Decidable c]
    (p : c → PMF α) (q : ¬c → PMF α) (x : α) :
    x ∈ (if h : c then p h else q h).support ↔
      (∃ h, x ∈ (p h).support) ∨ ∃ h, x ∈ (q h).support := by
  rw [apply_dite (fun p : PMF α => x ∈ p.support), dite_prop_iff_or]

/-- A possible result of a conditional program is a possible result of the branch the condition
selects. -/
theorem OracleComp.mem_supportWith_ite_iff {ι : Type*} {spec : OracleSpec ι} {α : Type*}
    {possible : (q : ι) → Set (spec q)} (c : Prop) [Decidable c] (p q : OracleComp spec α)
    (x : α) :
    x ∈ supportWith possible (if c then p else q) ↔
      c ∧ x ∈ supportWith possible p ∨ ¬c ∧ x ∈ supportWith possible q := by
  by_cases hc : c <;> simp [hc]

attribute [supp_norm]
  -- monad notation on `PMF`, and the law of a closed program
  Probability.PMF.monad_bind_eq_bind Probability.PMF.monad_pure_eq_pure PMF.monad_map_eq_map
  ProbComp.eval_bind ProbComp.eval_freeMBind ProbComp.eval_pure
  ProbComp.eval_map ProbComp.eval_freeMMap ProbComp.eval_unifFin ProbComp.eval_uniform
  -- supports of `PMF`
  PMF.mem_support_bind_iff PMF.mem_support_map_iff PMF.mem_support_pure_iff
  Probability.PMF.mem_support_ite_iff Probability.PMF.mem_support_dite_iff
  Probability.PMF.mem_support_uniformOfFintype
  -- possible results of oracle programs
  OracleComp.mem_supportWith_bind_iff OracleComp.mem_supportWith_freeMBind_iff
  OracleComp.mem_supportWith_map_iff OracleComp.mem_supportWith_freeMMap_iff
  OracleComp.supportWith_pure OracleComp.supportWith_query OracleComp.mem_supportWith_ite_iff
  ProbComp.mem_support_unifFin
  -- the shape of the result
  Set.mem_singleton_iff Set.mem_univ true_and and_true exists_eq_left Prod.mk.injEq
  -- a decided condition selects its branch, also inside a program the set cannot split
  ite_true ite_false dite_true dite_false not_true_eq_false not_false_eq_true false_and false_or
  or_false

end Cslib

end

public meta section

namespace Cslib.Tactic.SuppCases

open Lean Meta Elab Tactic Parser.Tactic

/-- Whether `e`, a set, is the support of a `PMF` or the possible results of an `OracleComp`
program. -/
private def isSupport (e : Expr) : Bool :=
  let f := e.cleanupAnnotations.headBeta.getAppFn
  f.isConstOf ``PMF.support || f.isConstOf ``Cslib.OracleComp.supportWith ||
    f.isConstOf ``Cslib.OracleComp.support

/-- Whether `e` is a support set or a singleton set produced by `OracleComp.supportWith_pure`. -/
private def isNormalizableSet (e : Expr) : Bool :=
  isSupport e || e.cleanupAnnotations.headBeta.getAppFn.isConstOf ``Singleton.singleton

/-- Whether `e` states a membership in a support (`isSupport`). -/
private def isSupportMembership (e : Expr) : Bool :=
  match_expr e.cleanupAnnotations with
  | Membership.mem _ _ _ s _ => isSupport s
  | _ => false

/-- Whether `e` states a membership in a support or singleton set (`isNormalizableSet`). -/
private def isNormalizableMem (e : Expr) : Bool :=
  match_expr e.cleanupAnnotations with
  | Membership.mem _ _ _ s _ => isNormalizableSet s
  | _ => false

/-- Align the element type argument of `PMF.support`, `OracleComp.support` or
`OracleComp.supportWith` (and of a direct `PMF.pure` argument) with its inner term's type. -/
private def normalizeSupport (s : Expr) : MetaM Expr := do
  let s := s.cleanupAnnotations.headBeta
  let .const _ us := s.getAppFn | return s
  match_expr s with
  | PMF.support _ m =>
    let m' := m.cleanupAnnotations.headBeta
    let m ← match_expr m' with
      | PMF.pure _ a =>
        if let .const _ pUs := m'.getAppFn then
          pure <| mkApp2 (mkConst ``PMF.pure pUs) (← instantiateMVars (← inferType a)) a
        else pure m
      | _ => pure m
    match_expr ← whnfR (← instantiateMVars (← inferType m)) with
    | PMF α => return mkApp2 (mkConst ``PMF.support us) α m
    | _ => return s
  | Cslib.OracleComp.support ι spec _ m =>
    match_expr ← whnfR (← instantiateMVars (← inferType m)) with
    | PFunctor.FreeM _ α => return mkApp4 (mkConst ``Cslib.OracleComp.support us) ι spec α m
    | _ => return s
  | Cslib.OracleComp.supportWith ι spec _ possible m =>
    match_expr ← whnfR (← instantiateMVars (← inferType m)) with
    | PFunctor.FreeM _ α =>
      return mkApp5 (mkConst ``Cslib.OracleComp.supportWith us) ι spec α possible m
    | _ => return s
  | _ => return s

/-- Coerce `x` to inferred type `α` via fresh local identity `let` bindings, descending into
`Prod.mk` so `Prod.mk.injEq` still fires on pairs with semireducible components. -/
private partial def coerceElem (g : MVarId) (x α : Expr) (wraps : Array FVarId := #[]) :
    MetaM (MVarId × Expr × Array FVarId) :=
  g.withContext do
    if ← withNewMCtxDepth (withReducible (isDefEq (← instantiateMVars (← inferType x)) α)) then
      return (g, x, wraps)
    let x' := x.cleanupAnnotations
    let αWhnf ← whnfR α
    match_expr x' with
    | Prod.mk _ _ x₁ x₂ =>
      match_expr αWhnf with
      | Prod α₁ α₂ =>
        if let .const _ [u₁, u₂] := αWhnf.cleanupAnnotations.getAppFn then
          let (g, y₁, wraps) ← coerceElem g x₁ α₁ wraps
          let (g, y₂, wraps) ← coerceElem g x₂ α₂ wraps
          return (g, mkApp4 (mkConst ``Prod.mk [u₁, u₂]) α₁ α₂ y₁ y₂, wraps)
      | _ => pure ()
    | _ => pure ()
    let fnTy ← mkArrow α α
    let g ← g.define (← mkFreshUserName `_suppWrap) fnTy (mkLambda `a .default α (.bvar 0))
    let (w, g) ← g.intro1P
    return (g, mkApp (.fvar w) x, wraps.push w)

/-- Align `@Membership.mem` and its support term with the inferred element type `α` so `simp`
matches `supp_norm` at reducible transparency across semireducible synonyms. When `x`'s type is
only definitionally equal to `α` at default transparency, introduces fresh local identity `let`
coercions before `name` and returns their `FVarId`s for `unwrapWrappers`. -/
private def normalizeSetMem (g : MVarId) (name : Name) :
    MetaM (MVarId × Bool × Array FVarId) :=
  g.withContext do
    let some d := (← getLCtx).findFromUserName? name | return (g, false, #[])
    let type := (← instantiateMVars d.type).cleanupAnnotations
    match_expr type with
    | Membership.mem _ _ inst s x =>
      unless isNormalizableSet s do return (g, false, #[])
      let s ← normalizeSupport s
      let sTy ← whnfR (← instantiateMVars (← inferType s))
      match_expr sTy with
      | Set α =>
        let .const _ [u] := sTy.cleanupAnnotations.getAppFn | return (g, false, #[])
        let instα := mkApp (mkConst ``Set.instMembership [u]) α
        let xTy ← instantiateMVars (← inferType x)
        unless ← withNewMCtxDepth (isDefEq inst instα <&&> isDefEq xTy α) do
          return (g, false, #[])
        let st ← saveState
        let (g', hFVar, x', wraps) ←
          if ← withNewMCtxDepth (withReducible (isDefEq xTy α)) then
            pure (g, d.fvarId, x, #[])
          else
            let (revFVars, g') ← g.revert #[d.fvarId]
            let (g', x', wraps) ← coerceElem g' x α
            let (reintroFVars, g') ← g'.introNP revFVars.size
            pure (g', reintroFVars[0]!, x', wraps)
        g'.withContext do
          let type' := mkApp5 (mkConst ``Membership.mem [u, u]) α sTy instα s x'
          if type' != type && (← withNewMCtxDepth (isDefEq type' type)) then
            return (← g'.replaceLocalDeclDefEq hFVar type', true, wraps)
          restoreState st
          return (g, false, #[])
      | _ => return (g, false, #[])
    | _ => return (g, false, #[])

/-- Strip all temporary identity `let` coercions in `wraps` from hypotheses and target, then clear
them from the local context. -/
private def unwrapWrappers (g : MVarId) (wraps : Array FVarId) : MetaM MVarId := do
  if wraps.isEmpty then return g
  let strip (e : Expr) : MetaM Expr :=
    transform e (pre := fun t =>
      t.withApp fun fn args => do
        if let .fvar fid := fn.cleanupAnnotations then
          if wraps.contains fid then
            if _ : 0 < args.size then
              return .visit (mkAppN args[0] (args.extract 1 args.size))
            else if let some val := ((← getLCtx).find? fid).bind LocalDecl.value? then
              return .done val
        return .continue)
  let stripIf (e : Expr) : MetaM (Option Expr) := do
    let e ← instantiateMVars e
    if !e.hasAnyFVar (wraps.contains ·) then return none
    let e' ← strip e
    if e' != e && (← withNewMCtxDepth (isDefEq e' e)) then return some e'
    return none
  let mut g := g
  for fid in (← g.withContext getLCtx).getFVarIds do
    if wraps.contains fid then continue
    g ← g.withContext do
      let some ld := (← getLCtx).find? fid | return g
      let t'? ← stripIf ld.type
      let v'? ← match ld.value? with
        | some v => stripIf v
        | none => pure none
      match t'?, v'? with
      | none, none => return g
      | some t', none => return ← g.replaceLocalDeclDefEq fid t'
      | _, some v' =>
        let lctxNew := (← getLCtx).modifyLocalDecl fid fun d =>
          let d := match t'? with | some t' => d.setType t' | none => d
          d.setValue v'
        withLCtx' lctxNew do
          withLocalInstances [lctxNew.get! fid] do
            let mvarDecl ← g.getDecl
            let mvarNew ← mkFreshExprMVar mvarDecl.type mvarDecl.kind mvarDecl.userName
            g.assign mvarNew
            return mvarNew.mvarId!
  g ← g.withContext do
    if let some tgt' ← stripIf (← g.getType) then return ← g.replaceTargetDefEq tgt'
    return g
  wraps.reverse.foldlM (fun g w => g.clear w) g

/-- Destructure the hypotheses named `todo` in `g` completely: introduce the witness and proof of
each existential, split conjunctions, case on disjunctions, close the goal at `False` or at an
equation of distinct constructors, invert an equation between applications of one constructor,
drop `True`, and substitute each equation one of whose sides is a local variable. Hypotheses are
tracked by name, since substituting reintroduces the hypotheses that mention the eliminated
variable under new identifiers; the names are fresh, so they show as inaccessible. Returns the
remaining goals. -/
private partial def destruct (g : MVarId) : List Name → MetaM (List MVarId)
  | [] => return [g]
  | n :: todo => g.withContext do
    let some d := (← getLCtx).findFromUserName? n | destruct g todo
    let type := (← instantiateMVars d.type).cleanupAnnotations
    let fresh (base : Name) : MetaM Name := mkFreshUserName base
    match_expr type with
    | False =>
      g.assign (← mkFalseElim (← g.getType) d.toExpr)
      return []
    | True => destruct (← g.clear d.fvarId) todo
    | Exists _ body =>
      let w ← fresh (if let .lam bn .. := body then bn else `w)
      let h ← fresh `h
      let #[s] ← g.cases d.fvarId #[{ varNames := [w, h] }] | throwError "supp_cases: \
        unexpected cases result"
      destruct s.mvarId (h :: todo)
    | And _ _ =>
      let l ← fresh `h
      let r ← fresh `h
      let #[s] ← g.cases d.fvarId #[{ varNames := [l, r] }] | throwError "supp_cases: \
        unexpected cases result"
      destruct s.mvarId (l :: r :: todo)
    | Or _ _ =>
      let l ← fresh `h
      let r ← fresh `h
      let #[sl, sr] ← g.cases d.fvarId #[{ varNames := [l] }, { varNames := [r] }]
        | throwError "supp_cases: unexpected cases result"
      return (← destruct sl.mvarId (l :: todo)) ++ (← destruct sr.mvarId (r :: todo))
    | Eq _ lhs rhs =>
      if lhs.isFVar || rhs.isFVar then
        if let some g' ← observing? (subst g d.fvarId) then
          return ← destruct g' todo
      else if let some gs ← observing? (g.cases d.fvarId) then
        -- distinct constructors or literals close the goal; an injection leaves one goal
        return ← gs.toList.flatMapM fun s => destruct s.mvarId todo
      destruct g todo
    | _ => destruct g todo

/-- `supp_cases h` inverts a hypothesis `h : x ∈ m.support`, where `m` is a `PMF` or an
`OracleComp` program (`OracleComp.supportWith`, `OracleComp.support`, `ProbComp`) built from
`bind`, `map`, `pure`, `if` and uniform draws; between `PMF`s the `if` may be dependent. It
rewrites `h` with the simp set `supp_norm` into existentials over the supports of the parts of
`m` and equations for its returned values, in the order of the program, then destructures it:

* `supp_cases h` destructures completely: each intermediate result and each support hypothesis
  is introduced with an inaccessible name, conditionals split into one goal per branch, and every
  equation one of whose sides is a local variable is substituted. Use it when the rest of the
  proof needs no names, or refers to hypotheses by type (`‹_›`, `assumption`, `omega`).
* `supp_cases h with ⟨a, ha, b, hb, rfl⟩` destructures with an `rcases` pattern instead.
* `supp_cases h [foo_def, hc]` first adds the given simp lemmas to the rewriting, to unfold a
  named program or decide a condition.
* After importing `CslibFrontier.Languages.Probabilistic.Oracle.Norm`,
  `supp_cases h [runWith_norm, foo_def]` also normalizes a stateful oracle run, retaining support
  hypotheses for opaque subprograms.

It fails when `h` does not state a membership in a support, when the simp set does not apply
to it (for instance because the program is a definition that must be unfolded first), or when
`with` is given and `supp_norm` leaves `h` as an unreduced support membership. -/
syntax (name := suppCases) "supp_cases " ident
  (" [" (simpStar <|> simpErase <|> simpLemma),* "]")? (" with " rcasesPatLo)? : tactic

elab_rules : tactic
  | `(tactic| supp_cases $h:ident $[[$args,*]]? $[with $pat]?) => focus <| withMainContext do
    let some d := (← getLCtx).findFromUserName? h.getId
      | throwError "supp_cases: unknown hypothesis `{h.getId}`"
    let type ← instantiateMVars d.type
    unless isSupportMembership type do
      throwError "supp_cases: `{h.getId}` does not state a membership in the support of a \
        distribution or program:{indentExpr type}"
    let args := (args.map (·.getElems)).getD #[]
    let normSet := mkIdent `supp_norm
    let normMem : TacticM (Bool × Array FVarId) := do
      let (g', changed, newWraps) ← normalizeSetMem (← getMainGoal) h.getId
      replaceMainGoal [g']
      return (changed, newWraps)
    let mut wraps : Array FVarId := #[]
    let (_, w0) ← normMem
    wraps := wraps ++ w0
    try
      evalTactic (← `(tactic| simp only [$normSet:ident, $args,*] at $h:ident))
    catch ex =>
      throwError "supp_cases: the simp set `supp_norm` does not apply to `{h.getId}`. If the \
        distribution is a definition or a local `let`, unfold it with \
        `supp_cases {h.getId} [foo]`.{indentExpr type}\n{ex.toMessageData}"
    if (← getUnsolvedGoals).isEmpty then return
    let needsRenorm ← withMainContext do
      if let some d' := (← getLCtx).findFromUserName? h.getId then
        return isNormalizableMem (← instantiateMVars d'.type)
      return false
    if needsRenorm then
      let (changed, w1) ← normMem
      wraps := wraps ++ w1
      if changed then
        try evalTactic (← `(tactic| simp only [$normSet:ident, $args,*] at $h:ident))
        catch _ => pure ()
    if (← getUnsolvedGoals).isEmpty then return
    replaceMainGoal [← unwrapWrappers (← getMainGoal) wraps]
    match pat with
    | some pat =>
      withMainContext do
        if let some d' := (← getLCtx).findFromUserName? h.getId then
          let type' ← instantiateMVars d'.type
          if isSupportMembership type' then
            throwError "supp_cases: `supp_norm` did not reduce the support membership `{h.getId}` \
              before applying `with`:{indentExpr type'}"
      evalTactic (← `(tactic| rcases $h:ident with $pat))
    | none => liftMetaTactic fun g => destruct g [h.getId]

end Cslib.Tactic.SuppCases

end
