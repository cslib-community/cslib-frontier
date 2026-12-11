/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public meta import CslibFrontier.Tactic.FinsetCard.Collect
public meta import Lean.Elab.Tactic

/-!
# Per-carrier Venn-fact synthesis for `finset_card`

Meta-level carrier reduction for `CslibFrontier.Tactic.FinsetCard`: extracts goal-relevant atoms,
synthesizes singleton/membership/filter/Venn-cardinality hypotheses for one carrier `α`, and emits
arithmetic facts ready for `omega`.
-/

public meta section

namespace Cslib.Tactic.FinsetCard

open Lean Meta Elab Tactic

private structure ParsedRel where
  kind : ℕ
  e₁ : FinsetCard.SetExpr
  e₂ : FinsetCard.SetExpr
  pf : Expr
  p₁? : Option Expr
  p₂? : Option Expr
  s : Expr
  t : Expr

/-- Extract `Finset α` expressions appearing directly in `goalTy` (before `falseOrByContra`). -/
private partial def collectGoalFinsets (α goalTy : Expr) : MetaM (Array Expr) := do
  let accRef ← IO.mkRef (#[] : Array Expr)
  let addIfCarrier (candα s : Expr) : MetaM Unit := do
    if ← withReducible (isDefEq candα α) then
      accRef.modify (pushUniqueExpr · s)
  let rec go (e : Expr) : MetaM Unit := do
    if e.hasLooseBVars then return
    let ec := e.cleanupAnnotations
    let fn := ec.getAppFn
    let args := ec.getAppArgs
    if fn.isConstOf ``Finset.card && args.size == 2 then
      addIfCarrier args[0]! args[1]!
    else if (fn.isConstOf ``LE.le || fn.isConstOf ``HasSubset.Subset) && args.size == 4 then
      if let some (cα, _) := finsetCarrier? args[0]! then
        addIfCarrier cα args[2]!; addIfCarrier cα args[3]!
    else if fn.isConstOf ``Disjoint && args.size == 5 then
      if let some (cα, _) := finsetCarrier? args[0]! then
        addIfCarrier cα args[3]!; addIfCarrier cα args[4]!
    else if (fn.isConstOf ``Eq || fn.isConstOf ``Ne) && args.size == 3 then
      if let some (cα, _) := finsetCarrier? args[0]! then
        addIfCarrier cα args[1]!; addIfCarrier cα args[2]!
    else if fn.isConstOf ``Finset.Nonempty && args.size == 2 then
      addIfCarrier args[0]! args[1]!
    match ec with
    | .app f a => go f; go a
    | .forallE _ d b _ => go d; if !b.hasLooseBVars then go b
    | .letE _ t v b _ => go t; go v; if !b.hasLooseBVars then go b
    | .mdata _ inner => go inner
    | _ => pure ()
  go goalTy
  accRef.get

/-- Check whether carrier `α` appears directly in `goalTy` (as `Finset α`, `Finset.card`,
`Finset.Nonempty`, `Fintype.card α`, or point equality/membership on `α`). -/
partial def carrierInGoal (α goalTy : Expr) : MetaM Bool := do
  let foundRef ← IO.mkRef false
  let checkCand (cand : Expr) : MetaM Unit := do
    if !(← foundRef.get) then
      if ← withReducible (isDefEq cand α) then
        foundRef.set true
  let rec go (e : Expr) : MetaM Unit := do
    if (← foundRef.get) || e.hasLooseBVars then return
    let ec := e.cleanupAnnotations
    let fn := ec.getAppFn
    let args := ec.getAppArgs
    if fn.isConstOf ``Finset && args.size == 1 then
      checkCand args[0]!
    else if (fn.isConstOf ``Finset.card || fn.isConstOf ``Finset.Nonempty ||
        fn.isConstOf ``Fintype.card) && args.size == 2 then
      checkCand args[0]!
    else if (fn.isConstOf ``Eq || fn.isConstOf ``Ne) && args.size == 3 then
      checkCand args[0]!
    else if fn.isConstOf ``Membership.mem && args.size == 5 then
      checkCand args[0]!
    match ec with
    | .app f a => go f; go a
    | .forallE _ d b _ => go d; if !b.hasLooseBVars then go b
    | .letE _ t v b _ => go t; go v; if !b.hasLooseBVars then go b
    | .mdata _ inner => go inner
    | _ => pure ()
  go goalTy
  foundRef.get

/-- Process one `CarrierData` and return all derived arithmetic `Hypothesis` facts for `omega`
(plus `atoms.size` for diagnostics). When `scopedAtoms` is non-empty, restricts the Venn atoms of
carrier `α` exclusively to those expressions. -/
def buildCarrierFacts (cd : CarrierData) (goalBeforeContra : Expr)
    (scopedAtoms : Array Expr := #[]) :
    MetaM (Array Hypothesis × ℕ) := do
  let α := cd.α
  let u := cd.u
  let fintype? ← synthInstance? (mkApp (mkConst ``Fintype [u]) α)
  let decEq := (← synthInstance? (mkApp (mkConst ``DecidableEq [u.succ]) α)).getD
    (mkApp (mkConst ``Classical.typeDecidableEq [u.succ]) α)
  let finsetTy := mkApp (mkConst ``Finset [u]) α
  let sdiffInst := mkApp2 (mkConst ``Finset.instSDiff [u]) α decEq
  let isScoped := !scopedAtoms.isEmpty

  let mut initScoped : Array Expr := #[]
  for s in scopedAtoms do
    let sc := s.cleanupAnnotations
    let fn := sc.getAppFn; let args := sc.getAppArgs
    if (fn.isConstOf ``EmptyCollection.emptyCollection || fn.isConstOf ``Bot.bot) &&
        args.size == 2 then
      continue
    if fn.isConstOf ``Finset.univ && args.size == 2 && fintype?.isSome then
      continue
    if !(← initScoped.anyM fun a => pure (a == s) <||> withReducible (isDefEq a s)) then
      initScoped := initScoped.push s

  let atomPtsRef ← IO.mkRef (#[] : Array Expr)
  if isScoped then
    for s in initScoped do
      let sc := (← peekFinsetLet s).cleanupAnnotations
      let fn := sc.getAppFn; let args := sc.getAppArgs
      if fn.isConstOf ``Singleton.singleton && args.size == 4 then
        if ← withReducible (isDefEq args[0]! α) then
          atomPtsRef.modify (pushUniqueExpr · args[3]!)
  else
    for s in cd.cardTerms do collectExplicitSingletonPts α s atomPtsRef
    for r in cd.setRels do
      let (s, t) := match r with
        | .subset a b _ | .disjoint a b _ | .notDisjoint a b _ | .eq a b _ | .ne a b _ => (a, b)
      collectExplicitSingletonPts α s atomPtsRef
      collectExplicitSingletonPts α t atomPtsRef
    let hasMemFact := cd.pointFacts.any fun
      | .mem .. | .notMem .. => true
      | .ne .. => false
    let hasFinsetOrUniv := !cd.cardTerms.isEmpty || !cd.setRels.isEmpty ||
      !cd.fintypeCards.isEmpty || hasMemFact
    if hasFinsetOrUniv then
      for pf in cd.pointFacts do
        if let .ne x y _ := pf then
          atomPtsRef.modify (fun a => pushUniqueExpr (pushUniqueExpr a x) y)
  let atomPts ← atomPtsRef.get

  let mut cardTerms := cd.cardTerms
  let mut setRels := cd.setRels
  let mut outFacts : Array Hypothesis := #[]
  let mut nonAtomMems : Array (Expr × Expr × Expr) := #[]
  let mut nonAtomNotMems : Array (Expr × Expr × Expr) := #[]

  for pt in atomPts do
    let sing := mkSingletonFinset α u pt
    cardTerms := pushUniqueExpr cardTerms sing
    let cardOnePf := mkApp2 (mkConst ``Finset.card_singleton [u]) α pt
    outFacts := outFacts.push
      { userName := `h_sing, type := ← inferType cardOnePf, value := cardOnePf }

  let mkCardPosOfMem (x s memPf : Expr) : MetaM Hypothesis := do
    let neZero := mkApp4 (mkConst ``Finset.card_ne_zero_of_mem [u]) α s x memPf
    let posPf := mkApp2 (mkConst ``Nat.pos_of_ne_zero)
      (mkApp2 (mkConst ``Finset.card [u]) α s) neZero
    return { userName := `h_mem_pos, type := ← inferType posPf, value := posPf }

  for pfact in cd.pointFacts do
    match pfact with
    | .mem x s pf =>
      if atomPts.any (· == x) then
        let sing := mkSingletonFinset α u x
        let subPf ← mkAppOptM ``Iff.mpr
          #[none, none, some (mkApp3 (mkConst ``Finset.singleton_subset_iff [u]) α s x), some pf]
        setRels := setRels.push (.subset sing s subPf)
      else
        nonAtomMems := nonAtomMems.push (x, s, pf)
        cardTerms := pushUniqueExpr cardTerms s
        outFacts := outFacts.push (← mkCardPosOfMem x s pf)
    | .notMem x t pf =>
      if atomPts.any (· == x) then
        let sing := mkSingletonFinset α u x
        let disjPf ← mkAppOptM ``Iff.mpr
          #[none, none, some (mkApp3 (mkConst ``Finset.disjoint_singleton_left [u]) α t x), some pf]
        setRels := setRels.push (.disjoint sing t disjPf)
      else
        nonAtomNotMems := nonAtomNotMems.push (x, t, pf)
        if let some ft := fintype? then
          let univ := mkApp2 (mkConst ``Finset.univ [u]) α ft
          let sd := mkApp4 (mkConst ``SDiff.sdiff [u]) finsetTy sdiffInst univ t
          cardTerms := pushUniqueExpr cardTerms sd
          let memUniv := mkApp3 (mkConst ``Finset.mem_univ [u]) α ft x
          let memSd ← mkAppOptM ``Iff.mpr
            #[none, none, some (mkApp5 (mkConst ``Finset.mem_sdiff [u]) α decEq univ t x),
              some (← mkAppM ``And.intro #[memUniv, pf])]
          outFacts := outFacts.push (← mkCardPosOfMem x sd memSd)
    | .ne x y pf =>
      if atomPts.any (· == x) && atomPts.any (· == y) then
        let singX := mkSingletonFinset α u x
        let singY := mkSingletonFinset α u y
        let disjPf ← mkAppOptM ``Iff.mpr
          #[none, none, some (mkApp3 (mkConst ``Finset.disjoint_singleton [u]) α x y), some pf]
        setRels := setRels.push (.disjoint singX singY disjPf)

  for (x, s, pfs) in nonAtomMems do
    for (x', t, pft) in nonAtomNotMems do
      if x == x' || (← withReducible (isDefEq x x')) then
        let sd := mkApp4 (mkConst ``SDiff.sdiff [u]) finsetTy sdiffInst s t
        cardTerms := pushUniqueExpr cardTerms sd
        let memProp ← mkAppOptM ``Membership.mem #[some α, some finsetTy, none, some t, some x]
        let pft' ← mkExpectedTypeHint pft (mkApp (mkConst ``Not) memProp)
        let memSd ← mkAppOptM ``Iff.mpr
          #[none, none, some (mkApp5 (mkConst ``Finset.mem_sdiff [u]) α decEq s t x),
            some (← mkAppM ``And.intro #[pfs, pft'])]
        outFacts := outFacts.push (← mkCardPosOfMem x sd memSd)

  if cardTerms.isEmpty && setRels.isEmpty && cd.fintypeCards.isEmpty then
    return (outFacts, 0)

  let parseAll (allowNew matchFirst : Bool) (ref : IO.Ref (Array Expr)) :
      MetaM (Array (Expr × FinsetCard.SetExpr × Option Expr) × Array ParsedRel) := do
    let mut pCards : Array (Expr × FinsetCard.SetExpr × Option Expr) := #[]
    for s in cardTerms do
      if let some (se, eqPf?) ← parseSetExpr α u decEq fintype? allowNew ref s matchFirst then
        pCards := pCards.push (s, se, eqPf?)
    let mut pRels : Array ParsedRel := #[]
    let parseBin (k : ℕ) (s t pf : Expr) (acc : Array ParsedRel) : MetaM (Array ParsedRel) := do
      if let (some (e₁, p₁?), some (e₂, p₂?)) ← (return (
          ← parseSetExpr α u decEq fintype? allowNew ref s matchFirst,
          ← parseSetExpr α u decEq fintype? allowNew ref t matchFirst)) then
        return acc.push ⟨k, e₁, e₂, pf, p₁?, p₂?, s, t⟩
      return acc
    for r in setRels do
      match r with
      | .subset s t pf => pRels ← parseBin 0 s t pf pRels
      | .disjoint s t pf => pRels ← parseBin 1 s t pf pRels
      | .notDisjoint s t pf => pRels ← parseBin 2 s t pf pRels
      | .eq s t pf => pRels ← parseBin 3 s t pf pRels
      | .ne s t pf => pRels ← parseBin 4 s t pf pRels
    return (pCards, pRels)

  let atomsRef ← IO.mkRef (if isScoped then initScoped else #[])
  let mut parsedCards : Array (Expr × FinsetCard.SetExpr × Option Expr) := #[]
  let mut parsedRels : Array ParsedRel := #[]
  if isScoped then
    if initScoped.size > maxAtoms then
      throwError "finset_card: carrier '{α}' has {initScoped.size} explicit atomic finsets \
        (limit: {maxAtoms}): {initScoped.toList}."
    let (pc, pr) ← parseAll false true atomsRef
    parsedCards := pc
    parsedRels := pr
  else
    let (pc0, pr0) ← parseAll true false atomsRef
    parsedCards := pc0
    parsedRels := pr0

    -- When unrelated outer hypotheses push `atoms` past `maxAtoms`, focus on the goal's connected
    -- component of ≤ `maxAtoms` atomic finsets, or skip carriers absent from the goal.
    if (← atomsRef.get).size > maxAtoms then
      let goalSets ← collectGoalFinsets α goalBeforeContra
      let focusRef ← IO.mkRef (#[] : Array Expr)
      for gs in goalSets do
        let _ ← parseSetExpr α u decEq fintype? true focusRef gs
      let seedSize := (← focusRef.get).size
      if 0 < seedSize && seedSize ≤ maxAtoms then
        for _ in [:2] do
          for r in setRels do
            let (s, t) := match r with
              | .subset a b _ | .disjoint a b _ | .notDisjoint a b _ | .eq a b _ | .ne a b _ =>
                (a, b)
            let cur ← focusRef.get
            let rRef ← IO.mkRef (#[] : Array Expr)
            let _ ← parseSetExpr α u decEq fintype? true rRef s
            let _ ← parseSetExpr α u decEq fintype? true rRef t
            let rAtoms ← rRef.get
            let overlaps ← rAtoms.anyM fun ra =>
              cur.anyM fun ca => pure (ca == ra) <||> withReducible (isDefEq ca ra)
            if overlaps then
              let tmpRef ← IO.mkRef cur
              for ra in rAtoms do
                let _ ← parseSetExpr α u decEq fintype? true tmpRef ra
              if (← tmpRef.get).size ≤ maxAtoms then
                focusRef.set (← tmpRef.get)
        atomsRef.set (← focusRef.get)
        let (pc, pr) ← parseAll false false atomsRef
        parsedCards := pc
        parsedRels := pr
      else if seedSize == 0 && !(← carrierInGoal α goalBeforeContra) then
        return (outFacts, 0)

  let atoms ← atomsRef.get
  if atoms.size > maxAtoms then
    throwError "finset_card: carrier '{α}' has {atoms.size} atomic finsets (limit: {maxAtoms}): \
      {atoms.toList}. Scope the active atoms with `finset_card [s₁, s₂, ...]` or combine \
      intermediate sets."

  -- Harvest zero-new-atom `Finset.filter` constraints among `atoms`
  for i in [:atoms.size] do
    let ai := (← peekFinsetLet atoms[i]!).cleanupAnnotations
    if ai.isAppOfArity ``Finset.filter 4 then
      let fArgs := ai.getAppArgs
      let p₁ := fArgs[1]!; let d₁ := fArgs[2]!; let base₁ := fArgs[3]!
      if !base₁.cleanupAnnotations.isAppOfArity ``Finset.univ 2 then
        if let some (eBase, pBase?) ←
            parseSetExpr α u decEq fintype? false atomsRef base₁ isScoped then
          let subPf := mkApp4 (mkConst ``Finset.filter_subset [u]) α p₁ d₁ base₁
          parsedRels := parsedRels.push ⟨0, .atom i, eBase, subPf, none, pBase?, ai, base₁⟩
      let fib₁? ← matchFiberPred? α p₁
      for j in [i + 1 : atoms.size] do
        let aj := (← peekFinsetLet atoms[j]!).cleanupAnnotations
        if aj.isAppOfArity ``Finset.filter 4 then
          let gArgs := aj.getAppArgs
          let p₂ := gArgs[1]!; let d₂ := gArgs[2]!; let base₂ := gArgs[3]!
          let isNeg₁₂ ← withLocalDeclD `x α (fun x =>
            withReducible do isDefEq (p₂.beta #[x]) (mkApp (mkConst ``Not) (p₁.beta #[x])))
          let isNeg₂₁ ← if isNeg₁₂ then pure false else withLocalDeclD `x α (fun x =>
            withReducible do isDefEq (p₁.beta #[x]) (mkApp (mkConst ``Not) (p₂.beta #[x])))
          if isNeg₁₂ || isNeg₂₁ then
            let (idxA, idxB, sA, sB, predP, decP, decNotP, aA, aB) :=
              if isNeg₁₂ then (i, j, base₁, base₂, p₁, d₁, d₂, ai, aj)
              else (j, i, base₂, base₁, p₂, d₂, d₁, aj, ai)
            let disjPf ← mkAppOptM ``Finset.disjoint_filter_filter_not
              #[some α, some sA, some sB, some predP, some decP, some decNotP]
            parsedRels := parsedRels.push
              ⟨1, .atom idxA, .atom idxB, disjPf, none, none, aA, aB⟩
            if sA == sB then
              if let some (eBase, pBase?) ←
                  parseSetExpr α u decEq fintype? false atomsRef sA isScoped then
                let partPf ← mkAppOptM ``Finset.filter_union_filter_not_eq
                  #[some α, some predP, some decP, some decEq, some decNotP, some sA]
                let lhs := mkApp4 (mkConst ``Max.max [u]) finsetTy
                  (mkApp2 (mkConst ``Finset.instMax [u]) α decEq) aA aB
                parsedRels := parsedRels.push
                  ⟨3, .union (.atom idxA) (.atom idxB), eBase, partPf, none, pBase?, lhs, sA⟩
          else if let some (β₁, fn₁, v₁) := fib₁? then
            if let some (β₂, fn₂, v₂) ← matchFiberPred? α p₂ then
              if (← withReducible (isDefEq β₁ β₂)) && (← withReducible (isDefEq fn₁ fn₂)) then
                if let some hne ← proveNeFast? β₁ v₁ v₂ then
                  let disjPf ← mkAppOptM ``FinsetCard.disjoint_filter_eq_of_ne
                    #[some α, some β₁, some base₁, some base₂, some fn₁, some v₁, some v₂,
                      some d₁, some d₂, some hne]
                  parsedRels := parsedRels.push
                    ⟨1, .atom i, .atom j, disjPf, none, none, ai, aj⟩
                  if base₁ == base₂ && β₁.cleanupAnnotations.isConstOf ``Bool then
                    let v₁c := v₁.cleanupAnnotations; let v₂c := v₂.cleanupAnnotations
                    let isTF := v₁c.isConstOf ``Bool.true && v₂c.isConstOf ``Bool.false
                    let isFT := v₁c.isConstOf ``Bool.false && v₂c.isConstOf ``Bool.true
                    if isTF || isFT then
                      if let some (eB, pB?) ←
                          parseSetExpr α u decEq fintype? false atomsRef base₁ isScoped then
                        let (idxT, idxF, dT, dF, aT, aF) :=
                          if isTF then (i, j, d₁, d₂, ai, aj) else (j, i, d₂, d₁, aj, ai)
                        let partPf ← mkAppOptM ``FinsetCard.filter_eq_true_union_filter_eq_false
                          #[some α, some decEq, some base₁, some fn₁, some dT, some dF]
                        let lhs := mkApp4 (mkConst ``Max.max [u]) finsetTy
                          (mkApp2 (mkConst ``Finset.instMax [u]) α decEq) aT aF
                        parsedRels := parsedRels.push
                          ⟨3, .union (.atom idxT) (.atom idxF), eB, partPf, none, pB?, lhs, base₁⟩

  let atomsList := atoms.toList
  let asExpr := mkFinsetListExpr α u atomsList
  let (U, hU) := match fintype? with
    | some ft =>
      (mkApp2 (mkConst ``Finset.univ [u]) α ft,
       mkApp3 (mkConst ``FinsetCard.allSubset_univ [u]) α ft asExpr)
    | none =>
      (mkApp3 (mkConst ``FinsetCard.unionAll [u]) α decEq asExpr,
       mkApp3 (mkConst ``FinsetCard.allSubset_unionAll [u]) α decEq asExpr)

  let denoteOf (se : FinsetCard.SetExpr) : Expr :=
    mkApp5 (mkConst ``FinsetCard.SetExpr.denote [u]) α decEq U asExpr (reflectSetExpr se)

  if let some ft := fintype? then
    let rhs := mkVennSumExpr α u decEq (fun _ => true) U atomsList
    for (fcExpr, ft₁) in cd.fintypeCards do
      let eqTy ← mkEq fcExpr rhs
      let rawPf := mkApp5 (mkConst ``FinsetCard.card_univ_eq_vennSum [u]) α ft₁ ft decEq asExpr
      let pf ← mkExpectedTypeHint rawPf eqTy
      outFacts := outFacts.push { userName := `h_univ_card, type := eqTy, value := pf }

  for (s, se, eqPf?) in parsedCards do
    let lhs := mkApp2 (mkConst ``Finset.card [u]) α s
    let rhs := mkVennSumExpr α u decEq (evalBoolMeta se) U atomsList
    let eqTy ← mkEq lhs rhs
    let basePf := mkApp6 (mkConst ``FinsetCard.card_denote_eq [u])
      α decEq U asExpr hU (reflectSetExpr se)
    let rawPf ← match eqPf? with
      | none => pure basePf
      | some eqPf =>
        let cardCongr ← mkCongrArg (mkApp (mkConst ``Finset.card [u]) α) eqPf
        mkEqTrans cardCongr basePf
    let pf ← mkExpectedTypeHint rawPf eqTy
    outFacts := outFacts.push { userName := `h_card, type := eqTy, value := pf }

  let zero := mkNatLit 0
  for r in parsedRels do
    let e₁ := r.e₁; let e₂ := r.e₂
    let p₁ ← match r.p₁? with | some p => pure p | none => mkEqRefl (denoteOf e₁)
    let p₂ ← match r.p₂? with | some p => pure p | none => mkEqRefl (denoteOf e₂)
    let re₁ := reflectSetExpr e₁; let re₂ := reflectSetExpr e₂
    let mkBinHyp (nm thm : Name) (comb : Bool → Bool → Bool) (isPos : Bool) :
        MetaM Hypothesis := do
      let v := mkVennSumExpr α u decEq (fun bs => comb (evalBoolMeta e₁ bs) (evalBoolMeta e₂ bs))
        U atomsList
      let ty ← if isPos then mkAppM ``LT.lt #[zero, v] else mkEq v zero
      let raw ← mkAppOptM thm #[some α, some decEq, some U, some asExpr, some hU, some re₁,
        some re₂, some r.s, some r.t, some p₁, some p₂, some r.pf]
      return { userName := nm, type := ty, value := ← mkExpectedTypeHint raw ty }
    if r.kind == 0 then
      outFacts := outFacts.push (← mkBinHyp `h_sub ``FinsetCard.subset_denote_mp (· && !·) false)
    else if r.kind == 1 then
      outFacts := outFacts.push (← mkBinHyp `h_disj ``FinsetCard.disjoint_denote_mp (· && ·) false)
    else if r.kind == 2 then
      outFacts := outFacts.push
        (← mkBinHyp `h_ndisj ``FinsetCard.not_disjoint_denote_mp (· && ·) true)
    else if r.kind == 3 then
      outFacts := outFacts.push (← mkBinHyp `h_eq ``FinsetCard.eq_denote_mp (· != ·) false)
    else if r.kind == 4 then
      outFacts := outFacts.push (← mkBinHyp `h_ne ``FinsetCard.ne_denote_mp (· != ·) true)

  return (outFacts, atoms.size)

end Cslib.Tactic.FinsetCard

end
