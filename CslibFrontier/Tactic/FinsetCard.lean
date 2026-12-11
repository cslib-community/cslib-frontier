/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Tactic.FinsetCard.Kernel
public meta import Lean.Elab.Tactic
public meta import CslibFrontier.Tactic.FailureNote
public meta import CslibFrontier.Tactic.FinIndex
public meta import CslibFrontier.Tactic.FinsetCard.Collect
public meta import CslibFrontier.Tactic.FinsetCard.Carrier

/-!
# Presburger cardinality, quorum-intersection, and pigeonhole solver for `Finset`

Distributed consensus, quorum-system, and combinatorial proofs repeatedly combine `Finset`
cardinalities with Boolean set algebra (`∅`, `Finset.univ`, `∪`, `∩`, `\`, `ᶜ`), point operations
(`{x}`, `insert`, `erase`), set relations (`⊆`, `=`, `≠`, `Disjoint`, `Finset.Nonempty`),
membership (`∈`, `∉`), `Finset.filter` subset and disjoint-fiber partitions, embedding/image size
bounds (`Finset.map`, `Finset.image`), and pigeonhole witness goals (`∃ x ∈ S, x ∉ F`,
`S.Nonempty`).

`finset_card` decides this quantifier-free Boolean Algebra with Presburger Arithmetic (BAPA)
fragment over each carrier type `α` present in the goal and hypotheses:

1. Optional bracket arguments `finset_card [d₁, s₁, h₁, …]` unfold named definitions `d₁` in the
   goal and relevant hypotheses, rewrite with quantified `=`/`↔` lemmas, scope the Venn atoms of a
   carrier to explicit `Finset` expressions `s₁` (avoiding the 5-atom cap and large-context blowup
   by treating compound or `let`-bound `s₁` as single atoms), and add proof hints `h₁`.
2. Existential nonemptiness and pigeonhole targets (`S.Nonempty`, `∃ x ∈ S, x ∉ T`,
   `∃ x, x ∈ S`, and `∃ x, x ∉ T` under `[Fintype α]`) reduce to strict positivity of the
   corresponding `Finset.card`.
3. Pre-pass size bridges record `(S.map emb).card = S.card`, `(S.image f).card = S.card` when
   `Function.Injective f` is in context (else `(S.image f).card ≤ S.card`), and
   `Fintype.card (Fin n) = n`, connecting multiple carrier types when an embedding or function maps
   between them.
4. For each carrier type `α`, atomic finsets are collected up to a hard cap (`maxAtoms = 5`, at
   most `32` Venn cells; points involved only in `∈`/`∉` without `≠` or `{·}`/`insert`/`erase`
   contribute zero-atom nonemptiness bounds instead of Venn atoms). Every compound Boolean
   expression and set relation reduces over a verified Venn-partition tree (`vennSum`, working both
   with `[Fintype α]` via `Finset.univ` and without `[Fintype α]` via `unionAll`) into nonnegative
   `ℕ` cell counts, harvested `Finset.filter` constraints (`filter_subset`, distinct-value fiber
   disjointness, and `Bool`/negation partitions) add zero new atoms, and `omega` closes the
   resulting linear system.

## Main definitions

* `finset_card`: close a quantifier-free `Finset` cardinality, quorum-intersection, set-relation,
  or pigeonhole goal via Venn decomposition and `omega`.
-/

public meta section

namespace Cslib.Tactic.FinsetCard

open Lean Meta Elab Tactic

/-- Reduce subset (`s ⊆ t` → `s \ t = ∅`), nonemptiness, or pigeonhole targets before
`falseOrByContra`. -/
private def tryReduceTarget (g : MVarId) : MetaM MVarId := g.withContext do
  let target := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let fn := target.getAppFn
  let args := target.getAppArgs
  if (fn.isConstOf ``LE.le || fn.isConstOf ``HasSubset.Subset) && args.size == 4 then
    if let some (α, u) := finsetCarrier? args[0]! then
      let s := args[2]!; let t := args[3]!
      let decEq := (← synthInstance? (mkApp (mkConst ``DecidableEq [u.succ]) α)).getD
        (mkApp (mkConst ``Classical.typeDecidableEq [u.succ]) α)
      let finsetTy := mkApp (mkConst ``Finset [u]) α
      let sd := mkApp4 (mkConst ``SDiff.sdiff [u]) finsetTy
        (mkApp2 (mkConst ``Finset.instSDiff [u]) α decEq) s t
      let emp ← mkAppOptM ``EmptyCollection.emptyCollection #[some finsetTy, none]
      let newTy ← mkEq sd emp
      let m ← mkFreshExprSyntheticOpaqueMVar newTy
      let pf ← mkAppOptM ``Iff.mp
        #[none, none,
          some (mkApp4 (mkConst ``Finset.sdiff_eq_empty_iff_subset [u]) α decEq s t),
          some m]
      if ← isDefEq (← inferType pf) target then
        g.assign (← mkExpectedTypeHint pf target)
        return m.mvarId!
  if fn.isConstOf ``Finset.Nonempty && args.size == 2 then
    let α := args[0]!; let u := fn.constLevels![0]!; let s := args[1]!
    let newTy ← mkAppM ``LT.lt #[mkNatLit 0, mkApp2 (mkConst ``Finset.card [u]) α s]
    let m ← mkFreshExprSyntheticOpaqueMVar newTy
    let pf ← mkAppOptM ``Iff.mp
      #[none, none, some (mkApp2 (mkConst ``Finset.card_pos [u]) α s), some m]
    g.assign pf
    return m.mvarId!
  if fn.isConstOf ``Exists && args.size == 2 then
    let α := args[0]!
    let .sort (.succ u) ← whnf (← inferType α) | return g
    let pred := args[1]!
    let decEq := (← synthInstance? (mkApp (mkConst ``DecidableEq [u.succ]) α)).getD
      (mkApp (mkConst ``Classical.typeDecidableEq [u.succ]) α)
    let action? ← withLocalDeclD `x α fun x => do
      let body := (pred.beta #[x]).cleanupAnnotations
      if body.isAppOfArity ``Membership.mem 5 then
        let bArgs := body.getAppArgs
        if (finsetCarrier? bArgs[1]!).isSome && bArgs[4]! == x &&
            !bArgs[3]!.containsFVar x.fvarId! then
          return some (0, bArgs[3]!, bArgs[3]!)
      if body.isAppOfArity ``And 2 then
        let a := body.getAppArgs[0]!.cleanupAnnotations
        let b := body.getAppArgs[1]!.cleanupAnnotations
        if a.isAppOfArity ``Membership.mem 5 && b.isAppOfArity ``Not 1 then
          let bm := b.appArg!.cleanupAnnotations
          if bm.isAppOfArity ``Membership.mem 5 then
            let aArgs := a.getAppArgs; let bArgs := bm.getAppArgs
            if (finsetCarrier? aArgs[1]!).isSome && (finsetCarrier? bArgs[1]!).isSome &&
                aArgs[4]! == x && bArgs[4]! == x &&
                !aArgs[3]!.containsFVar x.fvarId! && !bArgs[3]!.containsFVar x.fvarId! then
              return some (1, aArgs[3]!, bArgs[3]!)
      if body.isAppOfArity ``Not 1 then
        let bm := body.appArg!.cleanupAnnotations
        if bm.isAppOfArity ``Membership.mem 5 then
          let bArgs := bm.getAppArgs
          if (finsetCarrier? bArgs[1]!).isSome && bArgs[4]! == x &&
              !bArgs[3]!.containsFVar x.fvarId! then
            return some (2, bArgs[3]!, bArgs[3]!)
      return none
    if let some (kind, s, t) := action? then
      let finsetTy := mkApp (mkConst ``Finset [u]) α
      let sdiffInst := mkApp2 (mkConst ``Finset.instSDiff [u]) α decEq
      if kind == 0 then
        let newTy ← mkAppM ``LT.lt #[mkNatLit 0, mkApp2 (mkConst ``Finset.card [u]) α s]
        let m ← mkFreshExprSyntheticOpaqueMVar newTy
        let pf ← mkAppOptM ``Iff.mp
          #[none, none, some (mkApp2 (mkConst ``Finset.card_pos [u]) α s), some m]
        if ← isDefEq (← inferType pf) target then
          g.assign (← mkExpectedTypeHint pf target); return m.mvarId!
      else if kind == 1 then
        let sd := mkApp4 (mkConst ``SDiff.sdiff [u]) finsetTy sdiffInst s t
        let newTy ← mkAppM ``LT.lt #[mkNatLit 0, mkApp2 (mkConst ``Finset.card [u]) α sd]
        let m ← mkFreshExprSyntheticOpaqueMVar newTy
        let pf ← mkAppOptM ``FinsetCard.exists_mem_notMem_of_card_sdiff_pos
          #[some α, some decEq, some s, some t, some m]
        if ← isDefEq (← inferType pf) target then
          g.assign pf; return m.mvarId!
      else if kind == 2 then
        if let some ft ← synthInstance? (mkApp (mkConst ``Fintype [u]) α) then
          let univ := mkApp2 (mkConst ``Finset.univ [u]) α ft
          let sd := mkApp4 (mkConst ``SDiff.sdiff [u]) finsetTy sdiffInst univ t
          let newTy ← mkAppM ``LT.lt #[mkNatLit 0, mkApp2 (mkConst ``Finset.card [u]) α sd]
          let m ← mkFreshExprSyntheticOpaqueMVar newTy
          let pf ← mkAppOptM ``FinsetCard.exists_notMem_of_card_sdiff_univ_pos
            #[some α, some ft, some decEq, some t, some m]
          if ← isDefEq (← inferType pf) target then
            g.assign pf; return m.mvarId!
  return g

/-- Parse optional `finset_card [x₁, x₂, …]` bracket arguments into:
1. global `def`/`abbrev` names to delta-expand,
2. rewrite `simpLemma` syntax items (for quantified `=`/`↔` lemmas),
3. concrete proof terms to assert as local hypotheses, and
4. explicit `Finset` atom terms `(s, α, u)` scoping the Venn decomposition of carrier `α`. -/
private def classifyArgs (rawArgs : Array Term) :
    TacticM (NameSet × Array (TSyntax `Lean.Parser.Tactic.simpLemma) ×
      Array Hypothesis × Array (Expr × Expr × Level)) :=
  withMainContext do
  let mut defs : NameSet := {}
  let mut rwLemmas : Array (TSyntax `Lean.Parser.Tactic.simpLemma) := #[]
  let mut extraHyps : Array Hypothesis := #[]
  let mut scopedAtoms : Array (Expr × Expr × Level) := #[]
  for stx in rawArgs do
    if stx.raw.isIdent && ((← getLCtx).findFromUserName? stx.raw.getId).isNone then
      let name? ← try some <$> realizeGlobalConstNoOverload stx catch _ => pure none
      if let some name := name? then
        if let some info := (← getEnv).find? name then
          if info.isDef then
            defs := defs.insert name
            continue
          if info.type.isForall then
            let body ← forallTelescope info.type fun _ b => pure b.cleanupAnnotations
            if body.isAppOfArity ``Eq 3 || body.isAppOfArity ``Iff 2 then
              let sl ← `(Lean.Parser.Tactic.simpLemma| $stx:term)
              rwLemmas := rwLemmas.push sl
              continue
    let saved ← saveState
    let e ← try
      withoutRecover do
        let e0 ← elabTerm stx none
        Term.synthesizeSyntheticMVarsNoPostponing
        if (← instantiateMVars (← inferType e0)).isMVar then
          throwError "finset_card: could not infer type of '{stx}'"
        pure e0
    catch origErr =>
      saved.restore
      let u ← mkFreshLevelMVar
      let α ← mkFreshExprMVar (some (mkSort u.succ))
      try
        withoutRecover do
          let e1 ← elabTerm stx (some (mkApp (mkConst ``Finset [u]) α))
          Term.synthesizeSyntheticMVarsNoPostponing
          if (← instantiateMVars α).isMVar then
            throwError "finset_card: ambiguous carrier type for '{stx}'"
          pure e1
      catch _ =>
        saved.restore
        throw origErr
    let ty ← instantiateMVars (← inferType e)
    if ← isProp ty then
      if !ty.cleanupAnnotations.isAppOf ``Function.Injective then
        let tyWhnf ← whnfD ty
        if tyWhnf.isForall then
          let body ← forallTelescope ty fun _ b => pure b.cleanupAnnotations
          if body.isAppOfArity ``Eq 3 || body.isAppOfArity ``Iff 2 then
            let sl ← `(Lean.Parser.Tactic.simpLemma| $stx:term)
            rwLemmas := rwLemmas.push sl
            continue
      extraHyps := extraHyps.push { userName := `h_hint, type := ty, value := e }
    else if let some (α, u) := finsetCarrier? (← whnfR ty) then
      scopedAtoms := scopedAtoms.push (e, α, u)
    else
      throwError "finset_card: expected a definition to unfold, a `Finset` atom, or a proof term, \
        got '{stx}' of type{indentExpr ty}"
  return (defs, rwLemmas, extraHyps, scopedAtoms)

/-- Prove a quantifier-free `Finset` cardinality, quorum-intersection, set-relation (`⊆`, `=`,
`≠`, `Disjoint`, `Finset.Nonempty`), membership (`∈`, `∉`), or pigeonhole (`∃ x ∈ S, x ∉ F`) goal
by Venn-region decomposition (up to 5 atomic finsets per carrier type) followed by `omega`.

* `finset_card` inspects the goal and all local hypotheses across every carrier type `α`.
* `finset_card [d₁, s₁, h₁, …]` additionally unfolds named definitions `d₁`, rewrites with
  quantified `=`/`↔` lemmas, scopes a carrier's Venn atoms to explicit `Finset` expressions `s₁`
  (avoiding large-context blowup and allowing compound expressions as single atoms), and supplies
  extra proof terms `h₁` (such as injectivity witnesses, product bounds, or list-nodup
  cardinalities). -/
syntax (name := finsetCard) "finset_card" (" [" term,* "]")? : tactic

@[inherit_doc finsetCard]
elab_rules : tactic
  | `(tactic| finset_card $[[$args,*]]?) => focus do
    recordExtraModUse (isMeta := false) `Init.Omega
    recordExtraModUse (isMeta := false) `CslibFrontier.Tactic.FinsetCard.Kernel
    recordExtraModUse (isMeta := false) `CslibFrontier.Tactic.FinsetCard
    let rawArgs := (args.map (·.getElems)).getD #[]
    let (unfoldDefs, rwLemmas, extraHyps, rawScopedAtoms) ← classifyArgs rawArgs
    let mut scopedAtoms := rawScopedAtoms

    if !extraHyps.isEmpty then
      let g ← getMainGoal
      let (_, g) ← g.assertHypotheses extraHyps
      replaceMainGoal [g]

    if !rwLemmas.isEmpty then
      let g ← FinIndex.copyDepPropHyps (← getMainGoal)
      replaceMainGoal [g]
      withoutRecover <| evalTactic
        (← `(tactic| simp -failIfUnchanged only [$rwLemmas,*] at *))
      if (← getUnsolvedGoals).isEmpty then return

    if !unfoldDefs.isEmpty then
      let g ← getMainGoal
      let (g, expandedScoped) ← g.withContext do
        let mentionsDef (e : Expr) : Bool :=
          (e.find? fun t => match t.constName? with
            | some n => unfoldDefs.contains n | none => false).isSome
        let expand (e : Expr) : CoreM Expr := deltaExpand e (unfoldDefs.contains ·)
        let target ← instantiateMVars (← g.getType)
        let g ← if mentionsDef target then g.replaceTargetDefEq (← expand target) else pure g
        let unfoldedHyps ← (← getLCtx).foldlM (init := #[]) fun acc d => do
          if d.isImplementationDetail then return acc
          let ty ← instantiateMVars d.type
          unless mentionsDef ty && (← isProp ty) do return acc
          return acc.push { userName := d.userName, type := ← expand ty, value := d.toExpr }
        let (_, g) ← g.assertHypotheses unfoldedHyps
        let expandedScoped ← scopedAtoms.mapM fun (s, α, u) => do
          let s' ← if mentionsDef s then expand s else pure s
          return (s', α, u)
        return (g, expandedScoped)
      scopedAtoms := expandedScoped
      replaceMainGoal [g]

    let origGoal ← getMainGoal
    let g ← tryReduceTarget origGoal
    replaceMainGoal [g]

    let g ← getMainGoal
    let goalBeforeContra ← instantiateMVars (← g.getType)
    let some g ← g.falseOrByContra | replaceMainGoal []; return

    let (g, totalCarriers) ← g.withContext do
      let carriersRef ← IO.mkRef (#[] : Array CarrierData)
      let mapImgRef ← IO.mkRef (#[] : Array (Expr × Expr))
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        if ← isProp d.type then
          harvestHyp d.type d.toExpr carriersRef mapImgRef
      for (s, α, u) in scopedAtoms do
        let (cs, _) ← findOrInsertCarrier (← carriersRef.get) α u
        carriersRef.set cs
        scanSetExprForMapImg s carriersRef mapImgRef

      let mut derivedFacts : Array Hypothesis := #[]

      for (_, pf) in ← mapImgRef.get do
        derivedFacts := derivedFacts.push
          { userName := `h_map_img_card, type := ← inferType pf, value := pf }

      let carriers ← carriersRef.get
      let mut activeCarriers := 0
      for cd in carriers do
        let mut cdScoped : Array Expr := #[]
        for (s, sα, _) in scopedAtoms do
          if ← withReducible (isDefEq cd.α sα) then
            cdScoped := cdScoped.push s
        if !scopedAtoms.isEmpty && cdScoped.isEmpty &&
            !(← carrierInGoal cd.α goalBeforeContra) then
          continue
        let αc := cd.α.cleanupAnnotations
        if αc.isAppOfArity ``Fin 1 then
          let n := αc.appArg!
          let pf := mkApp (mkConst ``Fintype.card_fin) n
          derivedFacts := derivedFacts.push
            { userName := `h_card_fin, type := ← inferType pf, value := pf }
          let hasFinsetAct := !cd.cardTerms.isEmpty || !cd.setRels.isEmpty ||
            cd.pointFacts.any fun | .mem .. | .notMem .. => true | .ne .. => false
          if hasFinsetAct || !cd.fintypeCards.isEmpty || !cdScoped.isEmpty ||
              (!cd.pointFacts.isEmpty && (← carrierInGoal cd.α goalBeforeContra)) then
            let fc := (← inferType pf).getAppArgs[1]!
            let ft := fc.appArg!
            let cd' := if cd.fintypeCards.any (fun (x, _) => x == fc) then cd
              else { cd with fintypeCards := cd.fintypeCards.push (fc, ft) }
            let (facts, _) ← buildCarrierFacts cd' goalBeforeContra cdScoped
            derivedFacts := derivedFacts ++ facts
            activeCarriers := activeCarriers + 1
          else
            activeCarriers := activeCarriers + 1
        else
          if !cd.cardTerms.isEmpty || !cd.setRels.isEmpty || !cd.fintypeCards.isEmpty ||
              !cd.pointFacts.isEmpty || !cdScoped.isEmpty then
            let (facts, _) ← buildCarrierFacts cd goalBeforeContra cdScoped
            if !facts.isEmpty then
              derivedFacts := derivedFacts ++ facts
              activeCarriers := activeCarriers + 1

      if activeCarriers == 0 && derivedFacts.isEmpty then
        throwError "finset_card: no `Finset` or `Fintype.card` terms found; use `omega` for plain \
          arithmetic.{indentD origGoal}"

      let (_, g') ← g.assertHypotheses derivedFacts
      return (g', activeCarriers)

    replaceMainGoal [g]
    Cslib.Tactic.withFailureNote
      m!"finset_card reduced {totalCarriers} finite-set carrier(s) to Venn-region cardinalities, \
        and `omega` could not close the resulting Presburger goal:{indentD origGoal}\n\
        Supply opaque definitions, explicit `Finset` atoms, or nonlinear bounds with \
        `finset_card [arg₁, …]`." do
      evalTactic (← `(tactic| omega))

end Cslib.Tactic.FinsetCard

end
