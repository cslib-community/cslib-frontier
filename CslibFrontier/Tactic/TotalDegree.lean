/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.CommRing
public meta import Lean.Elab.Tactic.Omega

/-!
# Structural upper bounds on `MvPolynomial.totalDegree`

`total_degree` reduces a goal `p.totalDegree ≤ d` structurally through `0`, `1`, `C`, `X`,
`monomial`, `+`, `-`, unary `-`, `*`, `^`, `•`, `rename`, `map`, `aeval`, `ite`, `dite`,
`Finset.sum`, and `Finset.prod` (expanding non-atomic local `let`/`set` bindings and core beta
redexes), simplifying `0`/`1` bounds, instantiating local `totalDegree` hypotheses (including
`∧`-conjunctions) in nonlinear/indexed and quantified positions, and trying `omega` (with a
`card`/`length`/`range`/`Finsupp`/`le_totalDegree` fallback isolated from outer metavariables) on
each remaining `ℕ` obligation. Optional `[t₁, ...]` arguments unfold definitions, rewrite with
equality/iff lemmas, or supply extra degree/arithmetic facts. Subterms whose `totalDegree` already
appears in a local hypothesis stay atomic so context bounds are not weakened; unclosed `ℕ`
obligations are left as goals.

## Main definitions

* `total_degree`: reduce a `MvPolynomial.totalDegree` upper-bound goal `p.totalDegree ≤ d`.
-/

public section

namespace Cslib.Tactic.TotalDegree

/-- Internal tactic bridge lemma bounding `totalDegree` through `if ... then ... else ...`. -/
protected theorem totalDegree_ite_le {σ R : Type*} [CommSemiring R] {P : Prop} [Decidable P]
    {a b : MvPolynomial σ R} {d : ℕ}
    (ha : P → a.totalDegree ≤ d) (hb : ¬ P → b.totalDegree ≤ d) :
    (if P then a else b).totalDegree ≤ d := by
  split_ifs with h <;> [exact ha h; exact hb h]

/-- Internal tactic bridge lemma bounding `totalDegree` through dependent `if h : ...`. -/
protected theorem totalDegree_dite_le {σ R : Type*} [CommSemiring R] {P : Prop} [Decidable P]
    {a : P → MvPolynomial σ R} {b : ¬ P → MvPolynomial σ R} {d : ℕ}
    (ha : ∀ h : P, (a h).totalDegree ≤ d) (hb : ∀ h : ¬ P, (b h).totalDegree ≤ d) :
    (if h : P then a h else b h).totalDegree ≤ d := by
  split_ifs with h <;> [exact ha h; exact hb h]

/-- Internal tactic bridge lemma for `(MvPolynomial.aeval g P).totalDegree ≤ P.totalDegree * k`. -/
protected theorem totalDegree_aeval_le_mul {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] {g : τ → MvPolynomial σ S} {k : ℕ}
    (hg : ∀ i, (g i).totalDegree ≤ k) (P : MvPolynomial τ R) :
    (MvPolynomial.aeval g P).totalDegree ≤ P.totalDegree * k := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, IsScalarTower.algebraMap_apply R S (MvPolynomial σ S),
    MvPolynomial.algebraMap_eq, Finsupp.prod]
  refine (MvPolynomial.totalDegree_C_mul_le _ _).trans ?_
  refine (MvPolynomial.totalDegree_finsetProd_le (fun i _ =>
    (MvPolynomial.totalDegree_pow (g i) (m i)).trans (Nat.mul_le_mul_left (m i) (hg i)))).trans ?_
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right k (MvPolynomial.le_totalDegree hm)

open Lean Meta Elab Tactic

private meta def natVal? (e : Expr) : Option ℕ :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | e => match_expr e with
    | Zero.zero _ _ => some 0
    | One.one _ _ => some 1
    | OfNat.ofNat _ n _ => n.rawNatLit?
    | _ => none

private meta def totalDegreeInfo? (e : Expr) : Option (Expr × Expr × Expr × Expr) :=
  match_expr e.consumeMData with
  | MvPolynomial.totalDegree R σ inst p => some (R, σ, inst, p.consumeMData)
  | _ => none

private meta def collectTotalDegreeArgs (e : Expr) : MetaM (Array Expr) := do
  let ref ← IO.mkRef (#[] : Array Expr)
  (← instantiateMVars e).forEach fun sub => do
    if let some (_, _, _, q) := totalDegreeInfo? sub then
      if !q.hasLooseBVars then ref.modify (·.push q)
  ref.get

private meta def collectHypAtoms : MetaM (Array Expr) := do
  let mut out : Array Expr := #[]
  for ldecl in ← getLCtx do
    if !ldecl.isImplementationDetail then out := out ++ (← collectTotalDegreeArgs ldecl.type)
  return out

private meta def inAtoms (atoms : Array Expr) (p : Expr) : MetaM Bool :=
  atoms.anyM fun a => withNewMCtxDepth <| withTransparency .reducible (isDefEq a p)

/-- Expand one layer of core beta/`letE` reduction or a local `let`/`set` binding (including a
local `let`-bound bundled homomorphism applied via `DFunLike.coe`), without unfolding global
definitions or terms in `avoid`. -/
private meta def expandNonAtom? (avoid : Array Expr) (p : Expr) : MetaM (Option Expr) := do
  if ← inAtoms avoid p then return none
  let p' := (← whnfCore p).consumeMData
  if p' != p then return some p'
  if let .fvar id := p.getAppFn then
    if let some val := (← id.getDecl).value? then
      return some (val.beta p.getAppArgs).consumeMData
  match_expr p with
  | DFunLike.coe F α β inst fn arg =>
    if let .fvar id := fn.consumeMData then
      if let some val := (← id.getDecl).value? then
        return some (mkAppN p.getAppFn #[F, α, β, inst, val, arg]).consumeMData
  | _ => pure ()
  return none

private meta partial def splitConj (pf ty : Expr) : Array (Expr × Expr) :=
  match_expr ty.consumeMData with
  | And a b =>
    splitConj (mkApp3 (.const ``And.left []) a b pf) a ++
      splitConj (mkApp3 (.const ``And.right []) a b pf) b
  | _ => #[(pf, ty)]

/-- Find a local hypothesis or extra theorem proving `p.totalDegree ≤ b` (direct, quantified,
conjunction-wrapped, or membership-guarded), without assigning outer metavariables or replacing
terms in `avoid`. Prefers non-`totalDegree` bounds and skips self-equal or already-visited
`totalDegree` bounds. -/
private meta def lookupLocalBound? (p : Expr) (avoid : Array Expr) (allowTdRhs : Bool := true)
    (seen : Array Expr := #[]) (extra : Array Name := #[]) : MetaM (Option (Expr × Expr)) := do
  if ← inAtoms avoid p then return none
  let lctx ← getLCtx
  let mut tdFallback : Option (Expr × Expr) := none
  let mut cands : Array (Sum (Expr × Expr) Name) := #[]
  for decl? in lctx.decls.toArray.reverse do
    let some d := decl? | continue
    if d.isImplementationDetail || d.isAuxDecl then continue
    cands := cands.push (.inl (d.toExpr, d.type))
  for nm in extra do cands := cands.push (.inr nm)
  for cand in cands do
    let (direct?, fb?) ← withNewMCtxDepth do
      let (candPf, candTy) ← match cand with
        | .inl pair => pure pair
        | .inr nm => let c ← mkConstWithFreshMVarLevels nm; pure (c, ← inferType c)
      let (mvs, _, body) ← forallMetaTelescopeReducing (← instantiateMVars candTy)
      let mut fb : Option (Expr × Expr) := none
      for (leafPf, leafTy) in splitConj (mkAppN candPf mvs) body do
        if let some res ← withoutModifyingState <| observing? do
          let (mvs2, _, leafBody) ← forallMetaTelescopeReducing leafTy
          let some (_, lhs, rhs) := leafBody.consumeMData.le? | failure
          let some (_, _, _, q) := totalDegreeInfo? lhs | failure
          guard (← withTransparency .reducible (isDefEq q p))
          for mv in mvs ++ mvs2 do
            if ← mv.mvarId!.isAssigned then continue
            let ty ← instantiateMVars (← mv.mvarId!.getType)
            if (← isClass? ty).isSome then
              let .some inst ← trySynthInstance ty | failure
              guard (← isDefEq mv inst)
            else
              guard (← isProp ty)
              guard (← lctx.anyM fun h => do
                if h.isImplementationDetail || h.isAuxDecl then return false
                return (← observing? do
                  guard (← isDefEq (← instantiateMVars h.type) ty)
                  guard (← isDefEq mv h.toExpr)).isSome)
          let rhs' ← instantiateMVars rhs
          let pf ← instantiateMVars (mkAppN leafPf mvs2)
          guard (!rhs'.hasMVar && !pf.hasMVar && !pf.hasLevelMVar)
          if let some (_, _, _, q') := totalDegreeInfo? rhs' then
            guard allowTdRhs
            guard !(← withTransparency .reducible (isDefEq q' p))
            guard !(← inAtoms seen q')
          return (rhs', pf) then
          if (totalDegreeInfo? res.1).isNone then return (some res, fb)
          if fb.isNone then fb := some res
      return (none, fb)
    if let some res := direct? then return some res
    if tdFallback.isNone then tdFallback := fb?
  return tdFallback

/-- Peel a degree-preserving unary wrapper (`-a`, `c • a`, `rename f a`, `map φ a`), returning
`(inner, combinerName, stepProof)`. -/
private meta def peelUnary? (p : Expr) : MetaM (Option (Expr × Name × Expr)) := do
  match_expr p with
  | Neg.neg _ _ a =>
    return some (a, ``le_of_eq_of_le, ← mkAppM ``MvPolynomial.totalDegree_neg #[a])
  | HSMul.hSMul _ _ _ _ c a =>
    observing? do
      let sup ← mkAppOptM ``MvPolynomial.support_smul
        #[none, none, none, none, none, some c, some a]
      let pf ← mkAppM ``MvPolynomial.totalDegree_le_of_support_subset #[sup]
      let some (_, lhs, _) := (← inferType pf).le? | failure
      let some (_, _, _, p') := totalDegreeInfo? lhs | failure
      guard (← withNewMCtxDepth (isDefEq p' p))
      return (a, ``le_trans, pf)
  | DFunLike.coe _ _ _ _ fn arg =>
    match_expr fn.consumeMData with
    | MvPolynomial.rename _ _ _ _ f =>
      return some (arg, ``le_trans, ← mkAppM ``MvPolynomial.totalDegree_rename_le #[f, arg])
    | MvPolynomial.map _ _ _ _ _ φ =>
      return some (arg, ``le_trans, ← mkAppM ``MvPolynomial.totalDegree_map_le #[φ, arg])
    | _ => return none
  | _ => return none

private meta def simplifyMulBound (a b pf : Expr) : MetaM (Expr × Expr × Bool × Bool) := do
  let fold r lem arg :=
    return (r, ← mkAppM ``le_of_le_of_eq #[pf, ← mkAppM lem #[arg]], true, false)
  match natVal? a, natVal? b with
  | some 0, _ => fold (mkNatLit 0) ``Nat.zero_mul b
  | _, some 0 => fold (mkNatLit 0) ``Nat.mul_zero a
  | some 1, _ => fold b ``Nat.one_mul b
  | _, some 1 => fold a ``Nat.mul_one a
  | _, _ => return (← mkAppM ``HMul.hMul #[a, b], pf, true, false)

private meta def combineAddSub (rawLem leLem : Name) (a b da pa db pb : Expr) :
    MetaM (Expr × Expr × Bool × Bool) := do
  if natVal? da == some 0 then
    return (db, ← mkAppM leLem #[← mkAppM ``le_trans #[pa, ← mkAppM ``Nat.zero_le #[db]], pb],
      true, false)
  else if natVal? db == some 0 then
    return (da, ← mkAppM leLem #[pa, ← mkAppM ``le_trans #[pb, ← mkAppM ``Nat.zero_le #[da]]],
      true, false)
  else if da == db then
    return (da, ← mkAppM leLem #[pa, pb], true, false)
  else
    let pf ← mkAppM ``le_trans #[← mkAppM rawLem #[a, b], ← mkAppM ``max_le_max #[pa, pb]]
    return (← mkAppM ``Max.max #[da, db], pf, true, false)

private meta def combineIte (leLem : Name) (σ R inst c instDec a b da pa db pb : Expr) :
    MetaM (Expr × Expr × Bool × Bool) := do
  let lift pf hle := do
    forallBoundedTelescope (← inferType pf) (some 1) fun xs _ => do
      mkLambdaFVars xs (← mkAppM ``le_trans #[mkAppN pf xs, hle])
  let mk d pa' pb' := return (d, ← mkAppOptM leLem
    #[some σ, some R, some inst, some c, some instDec, some a, some b, some d, some pa',
      some pb'], true, false)
  if natVal? da == some 0 then mk db (← lift pa (← mkAppM ``Nat.zero_le #[db])) pb
  else if natVal? db == some 0 then mk da pa (← lift pb (← mkAppM ``Nat.zero_le #[da]))
  else if da == db then mk da pa pb
  else
    let d ← mkAppM ``Max.max #[da, db]
    mk d (← lift pa (← mkAppM ``le_max_left #[da, db]))
      (← lift pb (← mkAppM ``le_max_right #[da, db]))

/-- Synthesize `(bound, proof, changed, fromTdLookup)` with `proof : p.totalDegree ≤ bound`. -/
private meta partial def boundOf (atoms avoid seen : Array Expr) (extra : Array Name)
    (useHypBounds allowTdRhs : Bool) (R σ inst : Expr) (allowAtom : Bool) (p : Expr) :
    MetaM (Expr × Expr × Bool × Bool) := do
  let p := p.consumeMData
  let mkAtom : MetaM (Expr × Expr × Bool × Bool) := do
    if useHypBounds then
      if let some (b, pf) ← lookupLocalBound? p avoid allowTdRhs seen extra then
        return (b, pf, true, (totalDegreeInfo? b).isSome)
    let td ← mkAppOptM ``MvPolynomial.totalDegree #[some R, some σ, some inst, some p]
    return (td, ← mkAppM ``le_refl #[td], false, false)
  if allowAtom && ((← inAtoms atoms p) || (← inAtoms avoid p)) then return ← mkAtom
  if let some (a, comb, h) ← peelUnary? p then
    let (R', σ', inst') :=
      match (← inferType h).le?.bind fun (_, _, rhs) => totalDegreeInfo? rhs with
      | some (R', σ', inst', _) => (R', σ', inst') | none => (R, σ, inst)
    let (da, pa, _, _) ←
      boundOf atoms avoid seen extra useHypBounds allowTdRhs R' σ' inst' true a
    return (da, ← mkAppM comb #[h, pa], true, false)
  if let some k := natVal? p then
    if k == 0 || k == 1 then
      let lem := if k == 0 then ``MvPolynomial.totalDegree_zero else ``MvPolynomial.totalDegree_one
      let eq ← mkAppOptM lem #[some R, some σ, some inst]
      return (mkNatLit 0, ← mkAppM ``le_of_eq #[eq], true, false)
  let fallback : MetaM (Expr × Expr × Bool × Bool) := do
    if let some (b, pf) ← lookupLocalBound? p avoid allowTdRhs seen extra then
      return (b, pf, true, (totalDegreeInfo? b).isSome)
    if let some p' ← expandNonAtom? avoid p then
      return ← boundOf atoms avoid seen extra useHypBounds allowTdRhs R σ inst true p'
    mkAtom
  let boundIte (leLem : Name) (c instDec a b : Expr) (isDep : Bool) :
      MetaM (Expr × Expr × Bool × Bool) := do
    let branch (ty body : Expr) : MetaM (Expr × Expr) :=
      withLocalDeclD `hc ty fun hc => do
        let e := if isDep then body.beta #[hc] else body
        let (d, pf, _, _) ← boundOf atoms avoid seen extra true allowTdRhs R σ inst true e
        let d ← instantiateMVars d
        guard (!d.containsFVar hc.fvarId!)
        return (d, ← mkLambdaFVars #[hc] pf)
    if let some res ← observing? do
      let (da, pa) ← branch c a
      let (db, pb) ← branch (mkNot c) b
      combineIte leLem σ R inst c instDec a b da pa db pb
    then return res else fallback
  match_expr p with
  | MvPolynomial.X _ _ _ i =>
    let pf ← mkAppOptM ``MvPolynomial.totalDegree_X_le #[some σ, some R, some inst, some i]
    return (mkNatLit 1, pf, true, false)
  | HAdd.hAdd _ _ _ _ a b =>
    let (da, pa, _, _) ← boundOf atoms avoid seen extra useHypBounds allowTdRhs R σ inst true a
    let (db, pb, _, _) ← boundOf atoms avoid seen extra useHypBounds allowTdRhs R σ inst true b
    combineAddSub ``MvPolynomial.totalDegree_add ``MvPolynomial.totalDegree_add_le a b da pa db pb
  | HSub.hSub _ _ _ _ a b =>
    let (da, pa, _, _) ← boundOf atoms avoid seen extra useHypBounds allowTdRhs R σ inst true a
    let (db, pb, _, _) ← boundOf atoms avoid seen extra useHypBounds allowTdRhs R σ inst true b
    combineAddSub ``MvPolynomial.totalDegree_sub ``MvPolynomial.totalDegree_sub_le a b da pa db pb
  | HMul.hMul _ _ _ _ a b =>
    let (da, pa, _, _) ← boundOf atoms avoid seen extra useHypBounds allowTdRhs R σ inst true a
    let (db, pb, _, _) ← boundOf atoms avoid seen extra useHypBounds allowTdRhs R σ inst true b
    let pf ← mkAppM ``MvPolynomial.totalDegree_mul_le #[pa, pb]
    if natVal? da == some 0 then
      return (db, ← mkAppM ``le_of_le_of_eq #[pf, ← mkAppM ``Nat.zero_add #[db]], true, false)
    else if natVal? db == some 0 then
      return (da, ← mkAppM ``le_of_le_of_eq #[pf, ← mkAppM ``Nat.add_zero #[da]], true, false)
    else return (← mkAppM ``HAdd.hAdd #[da, db], pf, true, false)
  | HPow.hPow _ _ _ _ a n =>
    let (da, pa, ch, _) ← boundOf atoms avoid seen extra useHypBounds allowTdRhs R σ inst true a
    let (da, pa) ← if ch then pure (da, pa) else
      pure <| (← lookupLocalBound? a avoid allowTdRhs seen extra).getD (da, pa)
    let pf ← mkAppM ``le_trans
      #[← mkAppM ``MvPolynomial.totalDegree_pow #[a, n], ← mkAppM ``Nat.mul_le_mul_left #[n, pa]]
    simplifyMulBound n da pf
  | ite _ c instDec a b => boundIte ``TotalDegree.totalDegree_ite_le c instDec a b false
  | dite _ c instDec a b => boundIte ``TotalDegree.totalDegree_dite_le c instDec a b true
  | Finset.prod _ _ _ s f =>
    let .forallE n iTy _ bi ← whnfForall (← inferType f) | return ← fallback
    let res? ← withLocalDecl n bi iTy fun i => do
      withLocalDeclD `hi (← mkAppM ``Membership.mem #[s, i]) fun hi => do
        let (di, pi, _, _) ←
          boundOf atoms avoid seen extra true allowTdRhs R σ inst true (f.beta #[i])
        let di ← instantiateMVars di
        if di.containsFVar hi.fvarId! then return none
        let hfun ← mkLambdaFVars #[i, hi] pi
        if !di.containsFVar i.fvarId! then
          let pf ← mkAppM ``MvPolynomial.totalDegree_finsetProd_le_card_mul #[hfun]
          return some (← simplifyMulBound (← mkAppM ``Finset.card #[s]) di pf)
        else
          return some (← mkAppM ``Finset.sum #[s, ← mkLambdaFVars #[i] di],
            ← mkAppM ``MvPolynomial.totalDegree_finsetProd_le #[hfun], true, false)
    if let some res := res? then return res else fallback
  | Finset.sum _ _ _ s f =>
    let .forallE n iTy _ bi ← whnfForall (← inferType f) | return ← fallback
    let res? ← withLocalDecl n bi iTy fun i => do
      withLocalDeclD `hi (← mkAppM ``Membership.mem #[s, i]) fun hi => do
        let (di, pi, _, _) ←
          boundOf atoms avoid seen extra true allowTdRhs R σ inst true (f.beta #[i])
        let di ← instantiateMVars di
        if di.containsFVar i.fvarId! || di.containsFVar hi.fvarId! then return none
        return some (di, ← mkAppM ``MvPolynomial.totalDegree_finsetSum_le
          #[← mkLambdaFVars #[i, hi] pi], true, false)
    if let some res := res? then return res else fallback
  | DFunLike.coe _ _ _ _ fn arg =>
    match_expr fn.consumeMData with
    | MvPolynomial.C _ _ _ =>
      let eq ← mkAppOptM ``MvPolynomial.totalDegree_C #[some R, some σ, some inst, some arg]
      return (mkNatLit 0, ← mkAppM ``le_of_eq #[eq], true, false)
    | MvPolynomial.monomial _ _ _ s =>
      let pf ← mkAppM ``MvPolynomial.totalDegree_monomial_le #[s, arg]
      let some (_, _, b) := (← inferType pf).le? | return ← mkAtom
      return (b, pf, true, false)
    | MvPolynomial.aeval R' _ σ' instR' _ _ g =>
      let res? ← observing? do
        let (dg, pg) ← withLocalDeclD `i σ' fun i => do
          let (dg, pg, _, _) ←
            boundOf atoms avoid seen extra true allowTdRhs R σ inst true (g.beta #[i])
          let dg ← instantiateMVars dg
          guard (!dg.containsFVar i.fvarId!)
          return (dg, ← mkLambdaFVars #[i] pg)
        let (dP, pP, chP, _) ←
          boundOf atoms avoid seen extra useHypBounds allowTdRhs R' σ' instR' true arg
        let (dP, pP) ← if chP then pure (dP, pP) else
          pure <| (← lookupLocalBound? arg avoid allowTdRhs seen extra).getD (dP, pP)
        let h1 ← mkAppM ``TotalDegree.totalDegree_aeval_le_mul #[pg, arg]
        let some (_, lhs, _) := (← inferType h1).le? | failure
        let some (_, _, _, p') := totalDegreeInfo? lhs | failure
        guard (← withNewMCtxDepth (isDefEq p' p))
        let pf ← mkAppM ``le_trans #[h1, ← mkAppM ``Nat.mul_le_mul_right #[dg, pP]]
        simplifyMulBound dP dg pf
      if let some res := res? then return res else fallback
    | _ => fallback
  | _ => fallback

private meta def assertSupportBounds (g : MVarId) : MetaM MVarId := do
  let toAssert ← g.withContext do
    let mut out : Array (Expr × Expr) := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail || decl.isAuxDecl then continue
      let ty ← instantiateMVars decl.type
      if ty.hasMVar then continue
      match_expr ty.consumeMData with
      | Membership.mem _ _ _ s _ =>
        match_expr s.consumeMData with
        | MvPolynomial.support _ _ _ _ =>
          let some pf ← observing? (mkAppM ``MvPolynomial.le_totalDegree #[decl.toExpr]) | continue
          let pfTy ← instantiateMVars (← inferType pf)
          if !pfTy.hasMVar then out := out.push (pfTy, pf)
        | _ => continue
      | _ => continue
    return out
  toAssert.foldlM (init := g) fun g (ty, pf) => return (← (← g.assert `td_supp ty pf).intro1).2

private meta def tryCloseNatGoal (extraThms : Option SimpTheorems) (g : MVarId) :
    TacticM (List MVarId) := do
  let runIsolated (k : MVarId → TacticM Unit) : TacticM Bool := do
    let target ← g.withContext <| instantiateMVars (← g.getType)
    let saved ← getGoals
    let pf? ← g.withContext <| observing? (withNewMCtxDepth do
      let g' ← mkFreshExprSyntheticOpaqueMVar target
      let mut m := g'.mvarId!
      for fvarId in ← m.getNondepPropHyps do
        if (← m.withContext <| instantiateMVars (← fvarId.getType)).hasMVar then
          m ← m.clear fvarId
      k m
      guard (← getUnsolvedGoals).isEmpty
      instantiateMVars g')
    setGoals saved
    if let some pf := pf? then g.assign pf; return true
    return false
  let omegaTac (m : MVarId) : TacticM Unit := do
    setGoals [m]
    evalTactic (← `(tactic| first | exact le_rfl | exact Nat.zero_le _ | omega))
  if ← runIsolated omegaTac then return []
  if ← runIsolated fun m => do
    let m ← assertSupportBounds m
    let mut thms : SimpTheorems := ← ({} : SimpTheorems).addDeclToUnfold ``Finsupp.sum
    for n in #[``Finset.card_univ, ``Fintype.card_fin, ``Finset.mem_range,
        ``Finset.mem_antidiagonal, ``List.length_cons, ``id_eq] do thms ← thms.addConst n
    if (← getEnv).contains `Finsupp.degree_apply then thms ← thms.addConst `Finsupp.degree_apply
    let allThms := match extraThms with | some et => #[thms, et] | none => #[thms]
    let (some (_, m'), _) ← simpGoal m (← Simp.mkContext (simpTheorems := allThms))
      (fvarIdsToSimp := ← m.getNondepPropHyps) | setGoals []; return
    omegaTac m'
  then return []
  return [g]

private meta def assignStep (g : MVarId) (combName : Name) (stepPf newLhs rhs : Expr) :
    MetaM MVarId := do
  let g' ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[newLhs, rhs])
  g.assign (← mkAppM combName #[stepPf, g'])
  return g'.mvarId!

private meta partial def reduceLeGoal (atoms avoid seen : Array Expr) (extra : Array Name)
    (extraThms : Option SimpTheorems) (allowAtom : Bool) (tdFuel : ℕ) (g : MVarId) :
    TacticM (List MVarId × Bool) := g.withContext do
  let target := (← instantiateMVars (← g.getType)).consumeMData
  let some (_, lhs, rhs) := target.le? | return ([g], false)
  let some (R, σ, inst, p) := totalDegreeInfo? lhs | return ([g], false)
  let finish (g : MVarId) : TacticM (List MVarId × Bool) := do
    let rem ← tryCloseNatGoal extraThms g; return (rem, rem.isEmpty)
  if (← inAtoms atoms p) || (← inAtoms avoid p) then
    let (rem, done) ← finish g
    if done || allowAtom then return (rem, done)
  if let some (b, pf) ← lookupLocalBound? p avoid (tdFuel > 0) seen extra then
    let s ← saveState
    let rem ← tryCloseNatGoal extraThms (← assignStep g ``le_trans pf b rhs)
    if rem.isEmpty then return ([], true)
    restoreState s
  let recurse (gs : List MVarId) : TacticM (List MVarId × Bool) := do
    let mut out : List MVarId := []
    for sg in gs do out := out ++ (← reduceLeGoal atoms avoid seen extra extraThms true tdFuel sg).1
    return (out, true)
  if let some (a, comb, h) ← peelUnary? p then
    return ← recurse [← assignStep g comb h (← mkAppM ``MvPolynomial.totalDegree #[a]) rhs]
  match_expr p with
  | HAdd.hAdd _ _ _ _ _ _ => recurse (← g.applyConst ``MvPolynomial.totalDegree_add_le)
  | HSub.hSub _ _ _ _ _ _ => recurse (← g.applyConst ``MvPolynomial.totalDegree_sub_le)
  | ite _ _ _ _ _ =>
    let gs ← g.applyConst ``TotalDegree.totalDegree_ite_le
    recurse (← gs.mapM fun sg => return (← sg.intro1).2)
  | dite _ _ _ _ _ =>
    let gs ← g.applyConst ``TotalDegree.totalDegree_dite_le
    recurse (← gs.mapM fun sg => return (← sg.intro1).2)
  | Finset.sum _ _ _ _ _ =>
    let gs ← g.applyConst ``MvPolynomial.totalDegree_finsetSum_le
    recurse (← gs.mapM fun sg => return (← sg.introN 2).2)
  | _ =>
    if let some p' ← expandNonAtom? avoid p then
      let s ← saveState
      let newTd ← mkAppOptM ``MvPolynomial.totalDegree #[some R, some σ, some inst, some p']
      let g' ← g.replaceTargetDefEq (← mkAppM ``LE.le #[newTd, rhs])
      let (rem, prog) ← reduceLeGoal atoms avoid seen extra extraThms allowAtom tdFuel g'
      if prog then return (rem, true)
      restoreState s
    let (bound, pf, changed, fromTdLookup) ←
      boundOf atoms avoid seen extra false (tdFuel > 0) R σ inst false p
    if !changed then return ← finish g
    if (totalDegreeInfo? bound).isSome then
      let s ← saveState
      let g' ← assignStep g ``le_trans pf bound rhs
      if tdFuel == 0 then return (← tryCloseNatGoal extraThms g', true)
      let (rem, prog) ← reduceLeGoal atoms avoid (seen.push p) extra extraThms true (tdFuel - 1) g'
      if !fromTdLookup || prog then return (rem, true)
      restoreState s; return ← finish g
    return (← tryCloseNatGoal extraThms (← assignStep g ``le_trans pf bound rhs), true)

private meta def processArgs (g : MVarId) (args : Array (TSyntax `term)) :
    TacticM (Option MVarId × Array Name × Option SimpTheorems) := do
  let mut thms : SimpTheorems := {}
  let mut hasThms := false
  let mut extra : Array Name := #[]
  let mut toAssert : Array (Expr × Expr) := #[]
  let isEqOrIff ty := forallTelescopeReducing ty fun _ b =>
    let b := b.consumeMData; return b.isEq || b.isAppOfArity ``Iff 2
  let unfoldDef (t : TSyntax `term) (nm : Name) (thms : SimpTheorems) : TacticM SimpTheorems := do
    let .defnInfo _ ← getConstInfo nm
      | throwError "total_degree: argument `{t}` must be a definition name or a proposition"
    thms.addDeclToUnfold nm
  for t in args do
    if t.raw.isIdent && ((← getLCtx).findFromUserName? t.raw.getId).isNone then
      if let some nm ← observing? (resolveGlobalConstNoOverload t) then
        let info ← getConstInfo nm
        let ty := info.type
        if !(← isProp ty) then thms ← unfoldDef t nm thms; hasThms := true
        else if ← isEqOrIff ty then thms ← thms.addConst nm; hasThms := true
        else if !(← whnfCore ty).isForall && info.levelParams.isEmpty then
          toAssert := toAssert.push (ty, .const nm [])
        else extra := extra.push nm
        continue
    let e ← instantiateMVars (← elabTerm t none)
    let ty ← instantiateMVars (← inferType e)
    if !(← isProp ty) then
      let .const nm _ := e
        | throwError "total_degree: argument `{t}` must be a definition name or a proposition"
      thms ← unfoldDef t nm thms; hasThms := true
    else if ty.hasMVar || e.hasMVar then
      throwError "total_degree: argument `{t}` has unresolved metavariables"
    else if ← isEqOrIff ty then
      thms ← thms.add (Origin.other `total_degree) #[] e; hasThms := true
      if !e.isFVar then toAssert := toAssert.push (ty, e)
    else if !e.isFVar then toAssert := toAssert.push (ty, e)
  let g ← toAssert.foldlM (init := g) fun g (ty, e) =>
    return (← (← g.assert `td_arg ty e).intro1).2
  if !hasThms then return (some g, extra, none)
  let (g'?, _) ← simpTarget g (← Simp.mkContext (simpTheorems := #[thms]))
  return (g'?, extra, some thms)

/-- Reduce a `MvPolynomial.totalDegree` upper-bound goal `p.totalDegree ≤ d` structurally through
`0`, `1`, `C`, `X`, `monomial`, `+`, `-`, unary `-`, `*`, `^`, `•`, `rename`, `map`, `aeval`,
`ite`, `dite`, `Finset.sum`, and `Finset.prod` (expanding non-atomic local `let`/`set` bindings
and core beta redexes), then attempt `omega` (with a `card`/`length`/`range`/`Finsupp`/
`le_totalDegree` fallback) on each remaining `ℕ` bound.

Optional `[t₁, ...]` arguments unfold definitions, rewrite the goal with equality/iff lemmas, or
supply extra degree/arithmetic facts. Subterms whose `totalDegree` already appears in a local
hypothesis stay atomic so context bounds are not weakened; in nonlinear/indexed and quantified
positions, matching local hypotheses (including `∧`-conjunctions) are instantiated automatically.
Any reduced `ℕ` obligation that `omega` cannot close is left as a goal. -/
syntax (name := totalDegreeTac) "total_degree" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| total_degree $[ [ $args,* ] ]?) => withMainContext do
    let g ← getMainGoal
    let checkTarget (g : MVarId) : TacticM (Expr × Expr) := g.withContext do
      let target := (← instantiateMVars (← g.getType)).consumeMData
      let some (_, lhs, rhs) := target.le?
        | throwError "total_degree expects `p.totalDegree ≤ d`, got{indentExpr target}"
      let some _ := totalDegreeInfo? lhs
        | throwError "total_degree expects `p.totalDegree ≤ d`, got{indentExpr target}"
      return (target, rhs)
    let _ ← checkTarget g
    let (g?, extra, extraThms) ← match args with
      | some ts => processArgs g ts.getElems
      | none => pure (some g, #[], none)
    let some g := g? | replaceMainGoal []; return
    let (target, rhs) ← checkTarget g
    let (rem, progress) ← g.withContext do
      reduceLeGoal (← collectHypAtoms) (← collectTotalDegreeArgs rhs) #[] extra extraThms false 4 g
    unless progress do
      throwError "total_degree: nothing to decompose in{indentExpr target}"
    replaceMainGoal rem

end Cslib.Tactic.TotalDegree

end
