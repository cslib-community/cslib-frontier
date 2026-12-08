/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public meta import Lean.Elab.Tactic.Omega

/-!
# Nonlinear monotone inequalities on `ℕ`

`nat_bound` closes inequality goals `lhs ≤ rhs` and `lhs < rhs` on `ℕ` built from `+`, `*`, `^`,
and `/` using hypotheses already in context (plus optional hint terms `nat_bound [h₁, h₂]`).

`omega` treats variable products, powers, and quotients as opaque atoms, while `gcongr` and
`bound` require the left- and right-hand sides to match structurally. `nat_bound` bridges these
gaps using only Lean core `Nat` lemmas:

1. **Goal and division preprocessing:** reduces `a ≤ b / c` (`Nat.le_div_iff_mul_le`) and
   `a / c < b` (`Nat.div_lt_of_lt_mul`), and harvests local `≤` / `<` hypotheses plus
   `Nat.div_le_self` / `Nat.div_mul_le_self` for quotients in `lhs`.
2. **Directed monotone substitution:** rewrites bounded subterms of `lhs` (upper bounds) and `rhs`
   (lower bounds) through `+`, `*`, `^`, and `/` when the replaced atom is absent from the other
   side's bases.
3. **Canonical power-monomial normalization:** distributes products over small sums, splits
   `(a * b) ^ k`, collapses `(a ^ m) ^ n`, folds power-of-two bases (`4`–`64`), and combines
   equal bases (`Nat.pow_add`) and like monomials.
4. **Monomial and sum-of-products domination:** compares normalized monomials factor-by-factor
   (recursing on exponents), absorbs numeric coefficients into literal power bases `B ^ e`, drops
   positive excess RHS factors, and dominates multi-term LHS sums by coefficient budgets or
   power-of-base splitting.

All solver sub-calls run under `withNewMCtxDepth` with metavariable-bearing non-dependent
hypotheses cleared so outer metavariables are never assigned, and failure restores the proof state.

## Main definitions

* `nat_bound`, `nat_bound [h₁, h₂, …]`: close a nonlinear monotone `ℕ` inequality (`≤` or `<`).
-/

public meta section

namespace Cslib.Tactic.NatBound

open Lean Meta Elab Tactic

private def mkNat : Expr := mkConst ``Nat
private def mkAdd (a b : Expr) : MetaM Expr := mkAppM ``HAdd.hAdd #[a, b]
private def mkSub (a b : Expr) : MetaM Expr := mkAppM ``HSub.hSub #[a, b]
private def mkMul (a b : Expr) : MetaM Expr := mkAppM ``HMul.hMul #[a, b]
private def mkPow (a b : Expr) : MetaM Expr := mkAppM ``HPow.hPow #[a, b]
private def mkDiv (a b : Expr) : MetaM Expr := mkAppM ``HDiv.hDiv #[a, b]
private def mkRel (strict : Bool) (a b : Expr) : MetaM Expr :=
  mkAppM (if strict then ``LT.lt else ``LE.le) #[a, b]

private def natLit? (e : Expr) : Option ℕ :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | e => match_expr e with
    | Zero.zero _ _ => some 0
    | One.one _ _ => some 1
    | OfNat.ofNat _ n _ => n.rawNatLit?
    | _ => none

private def defEqSafe (a b : Expr) : MetaM Bool :=
  if a == b then return true
  else withNewMCtxDepth <| withTransparency .reducible <| isDefEq a b

private def matchNatRel? (e : Expr) : MetaM (Option (Bool × Expr × Expr)) := do
  let e := (← instantiateMVars e).cleanupAnnotations.consumeMData
  match_expr e with
  | LE.le α _ a b => if ← defEqSafe α mkNat then return some (false, a, b) else return none
  | LT.lt α _ a b => if ← defEqSafe α mkNat then return some (true, a, b) else return none
  | GE.ge α _ a b => if ← defEqSafe α mkNat then return some (false, b, a) else return none
  | GT.gt α _ a b => if ← defEqSafe α mkNat then return some (true, b, a) else return none
  | _ => return none

private def matchAdd? (e : Expr) : Option (Expr × Expr) :=
  match_expr e.consumeMData with
  | HAdd.hAdd _ _ _ _ a b => some (a, b) | Nat.add a b => some (a, b) | _ => none

private def matchMul? (e : Expr) : Option (Expr × Expr) :=
  match_expr e.consumeMData with
  | HMul.hMul _ _ _ _ a b => some (a, b) | Nat.mul a b => some (a, b) | _ => none

private def matchPow? (e : Expr) : Option (Expr × Expr) :=
  match_expr e.consumeMData with
  | HPow.hPow _ _ _ _ a b => some (a, b) | Nat.pow a b => some (a, b) | _ => none

private def matchDiv? (e : Expr) : Option (Expr × Expr) :=
  match_expr e.consumeMData with
  | HDiv.hDiv _ _ _ _ a b => some (a, b) | Nat.div a b => some (a, b) | _ => none

/-- Check whether `needle` occurs in `haystack` outside exponents of `^`. -/
private partial def containsBaseAtom (haystack needle : Expr) : MetaM Bool := do
  if ← defEqSafe haystack needle then return true
  if let some (a, b) := matchAdd? haystack <|> matchMul? haystack <|> matchDiv? haystack then
    return (← containsBaseAtom a needle) || (← containsBaseAtom b needle)
  if let some (a, _) := matchPow? haystack then return ← containsBaseAtom a needle
  return false

private partial def hasPow (e : Expr) : Bool :=
  if (matchPow? e).isSome then true
  else if let some (a, b) := matchAdd? e <|> matchMul? e then hasPow a || hasPow b
  else false

/-! ### Isolated solver primitives & relation combinators -/

private def clearMVarPropHyps (g : MVarId) : MetaM MVarId := do
  let mut g := g
  for fv in ← g.getNondepPropHyps do
    let ty ← g.withContext do instantiateMVars (← fv.getType)
    if ty.hasExprMVar then g ← g.tryClear fv
  return g

private def runIsolated (prop : Expr) (tac : TacticM Unit) : TermElabM (Option Expr) := do
  let s ← saveState
  try
    withNewMCtxDepth do
      let g ← mkFreshExprSyntheticOpaqueMVar prop
      let gId ← clearMVarPropHyps g.mvarId!
      let rest ← Tactic.run gId (withoutRecover tac)
      guard rest.isEmpty
      let pf ← instantiateMVars g
      guard !pf.hasExprMVar
      return some pf
  catch _ =>
    restoreState s
    return none

private def tryOmegaProp (prop : Expr) : TermElabM (Option Expr) := do
  -- Check `a ≤ a` and `0 ≤ b` at `.reducible` transparency so `2 ^ (r + 16)` is never unfolded.
  if let some (false, a, b) ← matchNatRel? prop then
    if ← defEqSafe a b then return some (← mkAppM ``Nat.le_refl #[a])
    if natLit? a == some 0 then return some (← mkAppM ``Nat.zero_le #[b])
  runIsolated prop (evalTactic (← `(tactic| omega)))

private def powNormBase : TacticM Unit := do
  evalTactic (← `(tactic|
    try simp only [
      Nat.mul_pow, ← Nat.pow_mul,
      show ∀ k, (4 : ℕ) ^ k = 2 ^ (2 * k) from fun k => (Nat.pow_mul 2 2 k).symm,
      show ∀ k, (8 : ℕ) ^ k = 2 ^ (3 * k) from fun k => (Nat.pow_mul 2 3 k).symm,
      show ∀ k, (16 : ℕ) ^ k = 2 ^ (4 * k) from fun k => (Nat.pow_mul 2 4 k).symm,
      show ∀ k, (32 : ℕ) ^ k = 2 ^ (5 * k) from fun k => (Nat.pow_mul 2 5 k).symm,
      show ∀ k, (64 : ℕ) ^ k = 2 ^ (6 * k) from fun k => (Nat.pow_mul 2 6 k).symm,
      Nat.pow_one, Nat.pow_zero, Nat.one_pow,
      Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.mul_zero,
      Nat.add_zero, Nat.zero_add]))

private def powCombineTac : TacticM Unit := do
  evalTactic (← `(tactic|
    try simp only [
      Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, ← Nat.pow_add,
      show ∀ a b m n : ℕ, a ^ m * (b * a ^ n) = b * a ^ (m + n) from
        fun a b m n => by rw [Nat.mul_left_comm, ← Nat.pow_add],
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]))

private def proveNatEq? (a b : Expr) : TermElabM (Option Expr) := do
  if ← defEqSafe a b then return some (← mkAppM ``Eq.refl #[a])
  let eqTy ← mkEq a b
  -- Try `ac_rfl` (never `rfl` at default transparency) before `grind` so `2 ^ 25` is never reduced.
  for (splitPow, useGrind) in #[(false, false), (true, false), (false, true), (true, true)] do
    if let some pf ← runIsolated eqTy do
      powNormBase
      if (← getUnsolvedGoals).isEmpty then return
      if splitPow then evalTactic (← `(tactic| try simp only [Nat.pow_add]))
      else powCombineTac
      if (← getUnsolvedGoals).isEmpty then return
      evalTactic (← if useGrind then `(tactic| try grind) else `(tactic| try ac_rfl)) then
      return some pf
  return none

private def proveLitRel? (strict : Bool) (a b : ℕ) : TermElabM (Option Expr) := do
  if !(if strict then a < b else a ≤ b) then return none
  runIsolated (← mkRel strict (mkNatLit a) (mkNatLit b)) (evalTactic (← `(tactic| decide)))

private partial def provePos? (e : Expr) : TermElabM (Option Expr) := do
  if let some n := natLit? e then
    return ← if n > 0 then proveLitRel? true 0 n else pure none
  if let some (a, b) := matchMul? e then
    if let (some ha, some hb) := (← provePos? a, ← provePos? b) then
      return some (← mkAppM ``Nat.mul_pos #[ha, hb])
  if let some (b, k) := matchPow? e then
    if let some hb ← provePos? b then
      return some (← mkAppOptM ``Nat.pow_pos #[some b, some k, some hb])
  if let some (a, b) := matchAdd? e then
    if let some ha ← provePos? a then
      return some (← mkAppM ``Nat.lt_of_lt_of_le #[ha, ← mkAppM ``Nat.le_add_right #[a, b]])
    if let some hb ← provePos? b then
      return some (← mkAppM ``Nat.lt_of_lt_of_le #[hb, ← mkAppM ``Nat.le_add_left #[b, a]])
  tryOmegaProp (← mkRel true (mkNatLit 0) e)

private def mkRelTrans (s1 s2 : Bool) (h1 h2 : Expr) : MetaM Expr :=
  match s1, s2 with
  | false, false => mkAppM ``Nat.le_trans #[h1, h2]
  | true, false => mkAppM ``Nat.lt_of_lt_of_le #[h1, h2]
  | false, true => mkAppM ``Nat.lt_of_le_of_lt #[h1, h2]
  | true, true => mkAppM ``Nat.lt_trans #[h1, h2]

private def combineAddRel (s1 : Bool) (h1 : Expr) (s2 : Bool) (h2 : Expr) :
    MetaM (Bool × Expr) := do
  if s1 && !s2 then return (true, ← mkAppM ``Nat.add_lt_add_of_lt_of_le #[h1, h2])
  else if s2 then
    let h1Le ← if s1 then mkAppM ``Nat.le_of_lt #[h1] else pure h1
    return (true, ← mkAppM ``Nat.add_lt_add_of_le_of_lt #[h1Le, h2])
  else return (false, ← mkAppM ``Nat.add_le_add #[h1, h2])

/-- Combine `h1 : l1 ≤/< r1` and `h2 : l2 ≤/< r2` into `l1 * l2 ≤/< r1 * r2`, preserving strictness
when `wantStrict` holds and a positive cofactor is provable. -/
private def combineMulRel (wantStrict : Bool) (l1 r1 : Expr) (s1 : Bool) (h1 : Expr)
    (l2 r2 : Expr) (s2 : Bool) (h2 : Expr) : TermElabM (Bool × Expr) := do
  if wantStrict && s1 then
    if let some hPos2 ← provePos? r2 then
      let h2Le ← if s2 then mkAppM ``Nat.le_of_lt #[h2] else pure h2
      let step1 ← mkAppM ``Nat.mul_le_mul_left #[l1, h2Le]
      let step2 ← mkAppM ``Nat.mul_lt_mul_of_pos_right #[h1, hPos2]
      return (true, ← mkAppM ``Nat.lt_of_le_of_lt #[step1, step2])
  if wantStrict && s2 then
    if let some hPos1 ← provePos? r1 then
      let h1Le ← if s1 then mkAppM ``Nat.le_of_lt #[h1] else pure h1
      let step1 ← mkAppM ``Nat.mul_le_mul_right #[l2, h1Le]
      let step2 ← mkAppM ``Nat.mul_lt_mul_of_pos_left #[h2, hPos1]
      return (true, ← mkAppM ``Nat.lt_of_le_of_lt #[step1, step2])
  let h1Le ← if s1 then mkAppM ``Nat.le_of_lt #[h1] else pure h1
  let h2Le ← if s2 then mkAppM ``Nat.le_of_lt #[h2] else pure h2
  return (false, ← mkAppM ``Nat.mul_le_mul #[h1Le, h2Le])

private def exactPow2? (n : ℕ) : Option ℕ :=
  if n < 4 || n > 64 then none
  else let p := Nat.log2 n; if p ≥ 2 && 2 ^ p == n then some p else none

private def minAbsorbExp? (strict : Bool) (c1 c2 B : ℕ) : Option ℕ :=
  if B < 2 || c2 == 0 then none
  else Id.run do
    let mut pow := B
    for k in [1:32] do
      if (if strict then c1 < c2 * pow else c1 ≤ c2 * pow) then return some k
      pow := pow * B
    return none

/-! ### Pure canonical power-monomial representation -/

private structure Mono where
  coeff : ℕ
  factors : Array (Expr × Expr)

private instance : Inhabited Mono := ⟨⟨0, #[]⟩⟩

private def prodExpr (fs : Array (Expr × Expr)) : MetaM Expr := do
  if fs.isEmpty then return mkNatLit 1
  let mut acc ← mkPow fs.back!.1 fs.back!.2
  for i in [0 : fs.size - 1] do
    let (b, e) := fs[fs.size - 2 - i]!
    acc ← mkMul (← mkPow b e) acc
  return acc

private def monoExpr (m : Mono) : MetaM Expr := do
  if m.factors.isEmpty then return mkNatLit m.coeff
  let p ← prodExpr m.factors
  if m.coeff == 1 then return p else mkMul (mkNatLit m.coeff) p

private def sumExpr (ms : Array Mono) : MetaM Expr := do
  if ms.isEmpty then return mkNatLit 0
  let mut acc ← monoExpr ms.back!
  for i in [0 : ms.size - 1] do
    acc ← mkAdd (← monoExpr ms[ms.size - 2 - i]!) acc
  return acc

private def insertFactorPure (fs : Array (Expr × Expr)) (b e : Expr) :
    MetaM (Array (Expr × Expr)) := do
  for i in [:fs.size] do
    if ← defEqSafe fs[i]!.1 b then return fs.set! i (b, ← mkAdd fs[i]!.2 e)
  let mut out : Array (Expr × Expr) := #[]
  let mut placed := false
  for (b0, e0) in fs do
    if !placed && Expr.lt b b0 then out := out.push (b, e); placed := true
    out := out.push (b0, e0)
  return if placed then out else out.push (b, e)

private def mulMonoPure (m1 m2 : Mono) : MetaM Mono := do
  let mut fs := m2.factors
  for (b, e) in m1.factors do fs ← insertFactorPure fs b e
  return { coeff := m1.coeff * m2.coeff, factors := fs }

private def powMonoPure (m : Mono) (k : Expr) : MetaM Mono := do
  let mut fs : Array (Expr × Expr) := #[]
  for (b, e) in m.factors do
    let ek ← if natLit? e == some 1 then pure k else mkMul e k
    fs ← insertFactorPure fs b ek
  match natLit? k with
  | some kv =>
    if m.coeff ≤ 1 || kv == 0 || (kv ≤ 12 && m.coeff ^ kv ≤ 100000) then
      return { coeff := m.coeff ^ kv, factors := fs }
  | none =>
    if m.coeff == 1 then return { coeff := 1, factors := fs }
  if let some p := exactPow2? m.coeff then
    return { coeff := 1, factors := ← insertFactorPure fs (mkNatLit 2) (← mkMul (mkNatLit p) k) }
  return { coeff := 1, factors := ← insertFactorPure fs (mkNatLit m.coeff) k }

private def addMonosPure (ms1 ms2 : Array Mono) : MetaM (Array Mono) := do
  let mut out := ms2
  for m in ms1 do
    if m.coeff == 0 then continue
    let mut merged := false
    for i in [:out.size] do
      let f1 := m.factors; let f2 := out[i]!.factors
      if f1.size == f2.size then
        let mut eq := true
        for j in [:f1.size] do
          if !(← defEqSafe f1[j]!.1 f2[j]!.1) || !(← defEqSafe f1[j]!.2 f2[j]!.2) then
            eq := false; break
        if eq then
          out := out.set! i { out[i]! with coeff := out[i]!.coeff + m.coeff }
          merged := true; break
    if !merged then out := out.push m
  return out

private partial def toSumOfMonos (e : Expr) : MetaM (Array Mono) := do
  if let some n := natLit? e then return if n == 0 then #[] else #[{ coeff := n, factors := #[] }]
  if let some (a, b) := matchAdd? e then return ← addMonosPure (← toSumOfMonos a) (← toSumOfMonos b)
  if let some (a, b) := matchMul? e then
    let msA ← toSumOfMonos a; let msB ← toSumOfMonos b
    if msA.size * msB.size ≤ 16 then
      let mut out : Array Mono := #[]
      for mA in msA do for mB in msB do out ← addMonosPure #[← mulMonoPure mA mB] out
      return out
    return #[← mulMonoPure { coeff := 1, factors := #[(a, mkNatLit 1)] }
      { coeff := 1, factors := #[(b, mkNatLit 1)] }]
  if let some (a, k) := matchPow? e then
    if natLit? k == some 0 then return #[{ coeff := 1, factors := #[] }]
    let msA ← toSumOfMonos a
    if h : msA.size = 1 then return #[← powMonoPure (msA[0]'(by omega)) k]
    return #[{ coeff := 1, factors := #[(a, k)] }]
  return #[{ coeff := 1, factors := #[(e, mkNatLit 1)] }]

/-! ### Context harvesting & directed monotone substitution -/

private structure NatHyp where
  strict : Bool
  lhs : Expr
  rhs : Expr
  pf : Expr

private instance : Inhabited NatHyp := ⟨⟨false, mkNat, mkNat, mkNat⟩⟩

private def collectNatHyps (goalLhs : Expr) : MetaM (Array NatHyp) := do
  let mut out : Array NatHyp := #[]
  for decl? in (← getLCtx).decls.toArray.reverse do
    let some d := decl? | continue
    if d.isImplementationDetail || d.isAuxDecl then continue
    let ty ← instantiateMVars d.type
    if ty.hasExprMVar then continue
    if let some (strict, a, b) ← matchNatRel? ty then
      out := out.push { strict, lhs := a, rhs := b, pf := d.toExpr }
      if strict then
        let lePf ← mkAppM ``Nat.le_of_lt #[d.toExpr]
        out := out.push { strict := false, lhs := a, rhs := b, pf := lePf }
  let divs ← IO.mkRef (#[] : Array (Expr × Expr))
  goalLhs.forEach fun sub => do
    if !sub.hasLooseBVars then
      if let some (a, b) := matchDiv? sub then divs.modify (·.push (a, b))
  for (a, b) in ← divs.get do
    for lem in #[``Nat.div_le_self, ``Nat.div_mul_le_self] do
      let pf ← mkAppM lem #[a, b]
      if let some (_, la, ra) ← matchNatRel? (← inferType pf) then
        out := out.push { strict := false, lhs := la, rhs := ra, pf }
  return out

private partial def monoRewrite (e src dst h : Expr) : TermElabM (Option (Expr × Expr)) := do
  if ← defEqSafe e src then return some (dst, h)
  if let some (a, b) := matchAdd? e then
    match (← monoRewrite a src dst h), (← monoRewrite b src dst h) with
    | none, none => return none
    | some (a', ha), none => return some (← mkAdd a' b, ← mkAppM ``Nat.add_le_add_right #[ha, b])
    | none, some (b', hb) => return some (← mkAdd a b', ← mkAppM ``Nat.add_le_add_left #[hb, a])
    | some (a', ha), some (b', hb) =>
      return some (← mkAdd a' b', ← mkAppM ``Nat.add_le_add #[ha, hb])
  if let some (a, b) := matchMul? e then
    match (← monoRewrite a src dst h), (← monoRewrite b src dst h) with
    | none, none => return none
    | some (a', ha), none => return some (← mkMul a' b, ← mkAppM ``Nat.mul_le_mul_right #[b, ha])
    | none, some (b', hb) => return some (← mkMul a b', ← mkAppM ``Nat.mul_le_mul_left #[a, hb])
    | some (a', ha), some (b', hb) =>
      return some (← mkMul a' b', ← mkAppM ``Nat.mul_le_mul #[ha, hb])
  if let some (a, k) := matchPow? e then
    let ra? ← monoRewrite a src dst h
    let rk? ← if hasPow dst then pure none else monoRewrite k src dst h
    match ra?, rk? with
    | none, none => return none
    | some (a', ha), none => return some (← mkPow a' k, ← mkAppM ``Nat.pow_le_pow_left #[ha, k])
    | none, some (k', hk) =>
      if let some hp ← provePos? a then
        return some (← mkPow a k', ← mkAppM ``Nat.pow_le_pow_right #[hp, hk])
    | some (a', ha), some (k', hk) =>
      let h1 ← mkAppM ``Nat.pow_le_pow_left #[ha, k]
      if let some hp ← provePos? a' then
        return some (← mkPow a' k',
          ← mkAppM ``Nat.le_trans #[h1, ← mkAppM ``Nat.pow_le_pow_right #[hp, hk]])
      return some (← mkPow a' k, h1)
  if let some (a, b) := matchDiv? e then
    if let some (a', ha) ← monoRewrite a src dst h then
      return some (← mkDiv a' b, ← mkAppM ``Nat.div_le_div_right #[ha])
  return none

private partial def monoRewriteStrict (e src dst h : Expr) : TermElabM (Option (Expr × Expr)) := do
  if ← defEqSafe e src then return some (dst, h)
  if let some (a, b) := matchAdd? e then
    if let some (a', ha) ← monoRewriteStrict a src dst h then
      return some (← mkAdd a' b, ← mkAppM ``Nat.add_lt_add_right #[ha, b])
    if let some (b', hb) ← monoRewriteStrict b src dst h then
      return some (← mkAdd a b', ← mkAppM ``Nat.add_lt_add_left #[hb, a])
  if let some (a, b) := matchMul? e then
    if let some (a', ha) ← monoRewriteStrict a src dst h then
      if let some hb ← provePos? b then
        return some (← mkMul a' b, ← mkAppM ``Nat.mul_lt_mul_of_pos_right #[ha, hb])
    if let some (b', hb) ← monoRewriteStrict b src dst h then
      if let some ha ← provePos? a then
        return some (← mkMul a b', ← mkAppM ``Nat.mul_lt_mul_of_pos_left #[hb, ha])
  if let some (a, k) := matchPow? e then
    if let some (a', ha) ← monoRewriteStrict a src dst h then
      if let some hk ← provePos? k then
        let hne ← mkAppM ``Nat.ne_of_gt #[hk]
        return some (← mkPow a' k, ← mkAppM ``Nat.pow_lt_pow_left #[ha, hne])
    if let some (k', hk) ← monoRewriteStrict k src dst h then
      if let some ha1 ← tryOmegaProp (← mkRel true (mkNatLit 1) a) then
        return some (← mkPow a k', ← mkAppM ``Nat.pow_lt_pow_right #[ha1, hk])
  return none

private def monoSubstLhs (lhs rhs : Expr) (hyps : Array NatHyp) (skipStrictSrc : Bool := false) :
    TermElabM (Expr × Expr) := do
  let order := (Array.range hyps.size).filter (fun i => hasPow hyps[i]!.rhs) ++
    (Array.range hyps.size).filter (fun i => !hasPow hyps[i]!.rhs)
  let mut cur := lhs; let mut pf ← mkAppM ``Nat.le_refl #[lhs]; let mut used : Array ℕ := #[]
  for _ in [:8] do
    let mut progressed := false
    for idx in order do
      let hyp := hyps[idx]!
      if hyp.strict || used.contains idx || (natLit? hyp.lhs).isSome then continue
      if skipStrictSrc && (← hyps.anyM fun h => return h.strict && (← defEqSafe h.lhs hyp.lhs)) then
        continue
      if (← containsBaseAtom rhs hyp.lhs) || (← containsBaseAtom hyp.rhs hyp.lhs) then continue
      if let some (next, step) ← monoRewrite cur hyp.lhs hyp.rhs hyp.pf then
        cur := next; pf ← mkAppM ``Nat.le_trans #[pf, step]
        used := used.push idx; progressed := true; break
    if !progressed then break
  return (cur, pf)

private def monoSubstRhs (lhs rhs : Expr) (hyps : Array NatHyp) : TermElabM (Expr × Expr) := do
  let mut cur := rhs; let mut pf ← mkAppM ``Nat.le_refl #[rhs]; let mut used : Array ℕ := #[]
  for _ in [:4] do
    let mut progressed := false
    for idx in [:hyps.size] do
      let hyp := hyps[idx]!
      if hyp.strict || used.contains idx || (natLit? hyp.rhs).isSome then continue
      if (← containsBaseAtom lhs hyp.rhs) || (← containsBaseAtom hyp.lhs hyp.rhs) then continue
      if ← defEqSafe cur hyp.rhs then
        cur := hyp.lhs; pf ← mkAppM ``Nat.le_trans #[hyp.pf, pf]
        used := used.push idx; progressed := true; break
    if !progressed then break
  return (cur, pf)

/-! ### Monomial & sum-of-products domination solver -/

private def bridgeEqRel (strict : Bool) (lhs eL eR rhs pf : Expr) : TermElabM (Option Expr) := do
  let some hL ← proveNatEq? lhs eL | return none
  let some hR ← proveNatEq? eR rhs | return none
  let h1 ← mkRelTrans false strict (← mkAppM ``Nat.le_of_eq #[hL]) pf
  return some (← mkRelTrans strict false h1 (← mkAppM ``Nat.le_of_eq #[hR]))

mutual

private partial def proveRel (depth : ℕ) (hyps : Array NatHyp) (strict : Bool) (lhs rhs : Expr) :
    TermElabM (Option Expr) := do
  if let some pf ← tryOmegaProp (← mkRel strict lhs rhs) then return some pf
  if depth == 0 then return none
  if !strict then
    if let some (b, c) := matchDiv? rhs then
      if let some hpos ← provePos? c then
        if let some hmul ← proveRel (depth - 1) hyps false (← mkMul lhs c) b then
          let iff ← mkAppOptM ``Nat.le_div_iff_mul_le #[some c, some lhs, some b, some hpos]
          return some (← mkAppM ``Iff.mpr #[iff, hmul])
  else if let some (a, c) := matchDiv? lhs then
    if let some hmul ← proveRel (depth - 1) hyps true a (← mkMul c rhs) then
      return some (← mkAppM ``Nat.div_lt_of_lt_mul #[hmul])
  if let some pf ← proveNormalized depth hyps strict lhs rhs then return some pf
  if strict then
    let (lhs1, hsub1) ← monoSubstLhs lhs rhs hyps (skipStrictSrc := true)
    for hyp in hyps do
      if !hyp.strict || (natLit? hyp.lhs).isSome then continue
      if (← containsBaseAtom rhs hyp.lhs) || (← containsBaseAtom hyp.rhs hyp.lhs) then continue
      if let some (lhs2, hst) ← monoRewriteStrict lhs1 hyp.lhs hyp.rhs hyp.pf then
        if let some pf2 ← proveRel (depth - 1) hyps false lhs2 rhs then
          return some (← mkRelTrans true false (← mkRelTrans false true hsub1 hst) pf2)
  let (rhs', hrhs) ← monoSubstRhs lhs rhs hyps
  if !(← defEqSafe rhs rhs') then
    if let some pf2 ← proveRel (depth - 1) hyps strict lhs rhs' then
      return some (← mkRelTrans strict false pf2 hrhs)
  let (lhs', hsub) ← monoSubstLhs lhs rhs hyps
  if !(← defEqSafe lhs lhs') then
    if let some pf2 ← proveRel (depth - 1) hyps strict lhs' rhs then
      return some (← mkRelTrans false strict hsub pf2)
  if !strict then
    if let some (a, c) := matchDiv? lhs then
      if let some hmul ← proveRel (depth - 1) hyps false a (← mkMul c rhs) then
        return some (← mkAppM ``Nat.div_le_of_le_mul #[hmul])
  else if let some hle ← proveRel (depth - 1) hyps false (← mkAdd lhs (mkNatLit 1)) rhs then
    return some (← mkAppM ``Nat.lt_of_succ_le #[hle])
  return none

private partial def proveNormalized (depth : ℕ) (hyps : Array NatHyp) (strict : Bool)
    (lhs rhs : Expr) : TermElabM (Option Expr) := do
  let msL ← toSumOfMonos lhs; let msR ← toSumOfMonos rhs
  let eL ← sumExpr msL; let eR ← sumExpr msR
  if let some pf ← tryOmegaProp (← mkRel strict eL eR) then
    return ← bridgeEqRel strict lhs eL eR rhs pf
  if let some pf ← proveSumRel depth hyps strict msL msR then
    return ← bridgeEqRel strict lhs eL eR rhs pf
  if !strict then
    for hyp in hyps do
      if hyp.strict then continue
      if ← defEqSafe hyp.rhs rhs then
        if ← defEqSafe eL (← sumExpr (← toSumOfMonos hyp.lhs)) then
          if let some hEq ← proveNatEq? lhs hyp.lhs then
            return some (← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.le_of_eq #[hEq], hyp.pf])
  return none

private partial def proveSumRel (depth : ℕ) (hyps : Array NatHyp) (strict : Bool)
    (msL msR : Array Mono) : TermElabM (Option Expr) := do
  if msL.isEmpty then
    return ← if !strict then pure (some (← mkAppM ``Nat.zero_le #[← sumExpr msR]))
      else provePos? (← sumExpr msR)
  if msR.isEmpty then return none
  if hL : msL.size = 1 then
    if hR : msR.size = 1 then
      return ← proveMonoRel depth hyps strict (msL[0]'(by omega)) (msR[0]'(by omega))
  if let some pf ← proveSumByBudget depth hyps strict msL msR then return some pf
  if hR : msR.size = 1 then
    return ← proveSumByPowSplit depth hyps strict msL (msR[0]'(by omega))
  return none

private partial def proveSumByBudget (depth : ℕ) (hyps : Array NatHyp) (strict : Bool)
    (msL msR : Array Mono) : TermElabM (Option Expr) := do
  let mut rem := msR.map (·.coeff)
  let mut matched : Array (ℕ × ℕ × Bool × Expr) := #[]
  let mut anyStrict := false
  for i in [:msL.size] do
    let mL := msL[i]!
    let mut found : Option (ℕ × ℕ × Bool × Expr) := none
    for j in [:msR.size] do
      if rem[j]! == 0 then continue
      let wantSt := strict && !anyStrict && (i + 1 == msL.size)
      let cands := if mL.coeff ≤ rem[j]! && mL.coeff > 0 then #[mL.coeff, 1, rem[j]!]
        else #[1, rem[j]!]
      for u in cands do
        if u > rem[j]! || u == 0 then continue
        let targetM : Mono := { coeff := u, factors := msR[j]!.factors }
        if wantSt then
          if let some pf ← proveMonoRel depth hyps true mL targetM then
            found := some (j, u, true, pf); break
        if let some pf ← proveMonoRel depth hyps false mL targetM then
          found := some (j, u, false, pf); break
      if found.isSome then break
    let some (j, u, isSt, pf) := found | return none
    rem := rem.set! j (rem[j]! - u)
    if isSt then anyStrict := true
    matched := matched.push (j, u, isSt, pf)
  let rec buildSum (i : ℕ) : TermElabM (Expr × Bool × Expr) := do
    let (j, u, isSt, pf) := matched[i]!
    let bE ← monoExpr { coeff := u, factors := msR[j]!.factors }
    if i + 1 == msL.size then return (bE, isSt, pf)
    let (rE, rSt, rPf) ← buildSum (i + 1)
    let (totSt, totPf) ← combineAddRel isSt pf rSt rPf
    return (← mkAdd bE rE, totSt, totPf)
  let (bSum, bStrict, hSum) ← buildSum 0
  let rhsE ← sumExpr msR
  if strict && !bStrict then
    for j in [:msR.size] do
      if rem[j]! > 0 then
        let pPos ← prodExpr msR[j]!.factors
        if let some hPos ← provePos? pPos then
          if let some hLe ← tryOmegaProp (← mkRel false (← mkAdd bSum pPos) rhsE) then
            let hLt ← mkAppM ``Nat.lt_of_lt_of_le
              #[← mkAppM ``Nat.add_lt_add_left #[hPos, bSum], hLe]
            return some (← mkAppM ``Nat.lt_of_le_of_lt #[hSum, hLt])
    return none
  let some hTail ← tryOmegaProp (← mkRel false bSum rhsE) | return none
  return some (← mkRelTrans bStrict false hSum hTail)

private partial def proveSumByPowSplit (depth : ℕ) (hyps : Array NatHyp) (strict : Bool)
    (msL : Array Mono) (mR : Mono) : TermElabM (Option Expr) := do
  if msL.size ≤ 1 || mR.coeff == 0 then return none
  for idx in [:mR.factors.size] do
    let (b, e) := mR.factors[idx]!
    let some B := natLit? b | continue
    let some k := minAbsorbExp? strict msL.size mR.coeff B | continue
    let kLit := mkNatLit k
    let some _ ← tryOmegaProp (← mkRel false kLit e) | continue
    let splitFs := mR.factors.set! idx (b, ← mkSub e kLit)
    let unitTarget : Mono := { coeff := 1, factors := splitFs }
    let mut pfs : Array Expr := #[]
    for mL in msL do
      if let some pf ← proveMonoRel depth hyps false mL unitTarget then pfs := pfs.push pf
      else break
    if pfs.size != msL.size then continue
    let uE ← monoExpr unitTarget
    let rec sumCopies (i : ℕ) : TermElabM (Expr × Expr) := do
      if i + 1 == pfs.size then return (uE, pfs[i]!)
      let (rE, rPf) ← sumCopies (i + 1)
      return (← mkAdd uE rE, ← mkAppM ``Nat.add_le_add #[pfs[i]!, rPf])
    let (copiesE, hCopies) ← sumCopies 0
    let lhsSplit : Mono := { coeff := msL.size, factors := splitFs }
    let some hCopiesLe ← tryOmegaProp (← mkRel false copiesE (← monoExpr lhsSplit)) | continue
    if let some h2 ← proveMonoRel depth hyps strict lhsSplit mR then
      return some (← mkRelTrans false strict (← mkAppM ``Nat.le_trans #[hCopies, hCopiesLe]) h2)
  return none

private partial def matchFactorPair (depth : ℕ) (hyps : Array NatHyp) (strict : Bool)
    (sameBaseOnly : Bool) (bL eL bR eR : Expr) : TermElabM (Option (Bool × Expr)) := do
  if ← defEqSafe bL bR then
    if ← defEqSafe eL eR then return some (false, ← mkAppM ``Nat.le_refl #[← mkPow bL eL])
    if let some hBpos ← provePos? bL then
      if strict then
        if let some hB1 ← tryOmegaProp (← mkRel true (mkNatLit 1) bL) then
          if let some hLt ← proveRel (depth - 1) hyps true eL eR then
            return some (true, ← mkAppM ``Nat.pow_lt_pow_right #[hB1, hLt])
      if let some hLe ← proveRel (depth - 1) hyps false eL eR then
        return some (false, ← mkAppM ``Nat.pow_le_pow_right #[hBpos, hLe])
    return none
  if sameBaseOnly then return none
  for st in (if strict then #[true, false] else #[false]) do
    if let some hB ← proveRel (depth - 1) hyps st bL bR then
      let h1? ← if st then
        if let some hE ← provePos? eL then
          pure (some (← mkAppM ``Nat.pow_lt_pow_left #[hB, ← mkAppM ``Nat.ne_of_gt #[hE]]))
        else pure none
      else pure (some (← mkAppM ``Nat.pow_le_pow_left #[hB, eL]))
      let some h1 := h1? | continue
      if ← defEqSafe eL eR then return some (st, h1)
      if let some hRpos ← provePos? bR then
        if let some hExp ← proveRel (depth - 1) hyps false eL eR then
          let h2 ← mkAppM ``Nat.pow_le_pow_right #[hRpos, hExp]
          return some (st, ← mkRelTrans st false h1 h2)
  return none

private partial def proveMonoRel (depth : ℕ) (hyps : Array NatHyp) (strict : Bool)
    (m1 m2 : Mono) : TermElabM (Option Expr) := do
  if m1.coeff == 0 then
    let e2 ← monoExpr m2
    if !strict then return some (← mkAppM ``Nat.zero_le #[e2])
    if let (some hp, some h0) := (← provePos? e2, ← proveNatEq? (← monoExpr m1) (mkNatLit 0)) then
      return some (← mkAppM ``Nat.lt_of_le_of_lt #[← mkAppM ``Nat.le_of_eq #[h0], hp])
    return none
  if m2.coeff == 0 then return none
  let mut usedR := Array.replicate m2.factors.size false
  let mut usedL := Array.replicate m1.factors.size false
  let mut pairs : Array (ℕ × Option ℕ × Bool × Expr) := #[]
  let mut cAbsorbed : Option (ℕ × Option ℕ × Bool × Expr) := none
  -- Pass 0: constant absorption into a literal base `B ≥ 2` on RHS (`c1 ≤/< c2 * B ^ k`).
  if (if strict then m1.coeff ≥ m2.coeff else m1.coeff > m2.coeff) then
    for rIdx in [:m2.factors.size] do
      let (bR, eR) := m2.factors[rIdx]!
      let some B := natLit? bR | continue
      let mut matchL? : Option ℕ := none
      for lIdx in [:m1.factors.size] do
        if !usedL[lIdx]! && (← defEqSafe m1.factors[lIdx]!.1 bR) then matchL? := some lIdx; break
      for absSt in (if strict then #[true, false] else #[false]) do
        let some k := minAbsorbExp? absSt m1.coeff m2.coeff B | continue
        let kLit := mkNatLit k; let c2Lit := mkNatLit m2.coeff
        let bPowK ← mkPow bR kLit
        let rhsLit ← mkMul c2Lit bPowK
        let some hLit ← runIsolated (← mkRel absSt (mkNatLit m1.coeff) rhsLit)
          (evalTactic (← `(tactic| decide))) | continue
        let some hBpos ← provePos? bR | continue
        let res? ← match matchL? with
          | some lIdx =>
            let eL := m1.factors[lIdx]!.2
            if let some hExp ← proveRel (depth - 1) hyps false (← mkAdd kLit eL) eR then
              let bPowL ← mkPow bR eL
              let hS1 ← if absSt then
                mkAppM ``Nat.mul_lt_mul_of_pos_right
                  #[hLit, ← mkAppOptM ``Nat.pow_pos #[some bR, some eL, some hBpos]]
              else mkAppM ``Nat.mul_le_mul_right #[bPowL, hLit]
              let hAssoc ← mkAppM ``Nat.mul_assoc #[c2Lit, bPowK, bPowL]
              let hPowAdd ← mkAppM ``Eq.symm #[← mkAppM ``Nat.pow_add #[bR, kLit, eL]]
              let fn ← withLocalDeclD `x mkNat fun x => do
                mkLambdaFVars #[x] (← mkMul c2Lit x)
              let hComb ← mkAppM ``congrArg #[fn, hPowAdd]
              let hEq ← mkAppM ``Eq.trans #[hAssoc, hComb]
              let hPow ← mkAppM ``Nat.pow_le_pow_right #[hBpos, hExp]
              let hS2 ← mkAppM ``Nat.mul_le_mul_left #[c2Lit, hPow]
              pure (some (← mkRelTrans absSt false
                (← mkRelTrans absSt false hS1 (← mkAppM ``Nat.le_of_eq #[hEq])) hS2))
            else pure none
          | none =>
            if let some hExp ← proveRel (depth - 1) hyps false kLit eR then
              let hPow ← mkAppM ``Nat.pow_le_pow_right #[hBpos, hExp]
              let hS2 ← mkAppM ``Nat.mul_le_mul_left #[c2Lit, hPow]
              pure (some (← mkRelTrans absSt false hLit hS2))
            else pure none
        if let some pf := res? then
          cAbsorbed := some (rIdx, matchL?, absSt, pf)
          usedR := usedR.set! rIdx true
          if let some lIdx := matchL? then usedL := usedL.set! lIdx true
          break
      if cAbsorbed.isSome then break
  if cAbsorbed.isNone && m1.coeff > m2.coeff then return none
  -- Pass 1 (same base) then Pass 2 (monotone base/exponent).
  for sameBaseOnly in #[true, false] do
    for lIdx in [:m1.factors.size] do
      if usedL[lIdx]! then continue
      let (bL, eL) := m1.factors[lIdx]!
      for rIdx in [:m2.factors.size] do
        if usedR[rIdx]! then continue
        let (bR, eR) := m2.factors[rIdx]!
        if let some (st, hp) ← matchFactorPair depth hyps strict sameBaseOnly bL eL bR eR then
          usedL := usedL.set! lIdx true; usedR := usedR.set! rIdx true
          pairs := pairs.push (rIdx, some lIdx, st, hp); break
  if usedL.any (!·) then return none
  -- Pass 3: excess RHS factors must be positive.
  for rIdx in [:m2.factors.size] do
    if usedR[rIdx]! then continue
    let some hPos ← provePos? (← mkPow m2.factors[rIdx]!.1 m2.factors[rIdx]!.2) | return none
    pairs := pairs.push (rIdx, none, false, hPos)
  -- Assemble proof from matched factor pairs and coefficient/absorbed head.
  let pairMap : Std.HashMap ℕ (Option ℕ × Bool × Expr) :=
    pairs.foldl (fun mp (r, ol, st, pf) => mp.insert r (ol, st, pf)) {}
  let nonAbsR := (Array.range m2.factors.size).filter fun r =>
    match cAbsorbed with | some (ra, _, _, _) => r != ra | none => true
  let rec buildRest (k : ℕ) : TermElabM (Option (Expr × Expr × Bool × Expr)) := do
    if h : k < nonAbsR.size then
      let r := nonAbsR[k]
      let rFac ← mkPow m2.factors[r]!.1 m2.factors[r]!.2
      let some (ol, fSt, fPf) := pairMap.get? r | return none
      let some (restL, restR, rSt, restPf) ← buildRest (k + 1) | return none
      match ol with
      | some lIdx =>
        let lFac ← mkPow m1.factors[lIdx]!.1 m1.factors[lIdx]!.2
        let (st, pf) ← combineMulRel strict lFac rFac fSt fPf restL restR rSt restPf
        return some (← mkMul lFac restL, ← mkMul rFac restR, st, pf)
      | none =>
        let hAbs ← mkAppM ``Nat.le_mul_of_pos_left #[restR, fPf]
        return some (restL, ← mkMul rFac restR, rSt, ← mkRelTrans rSt false restPf hAbs)
    else return some (mkNatLit 1, mkNatLit 1, false, ← mkAppM ``Nat.le_refl #[mkNatLit 1])
  let some (restL, restR, restSt, restPf) ← buildRest 0 | return none
  let c1Lit := mkNatLit m1.coeff; let c2Lit := mkNatLit m2.coeff
  let (headL, headR, headSt, headPf) ← match cAbsorbed with
    | some (rAbs, absL?, absSt, absPf) =>
      let hR ← mkMul c2Lit (← mkPow m2.factors[rAbs]!.1 m2.factors[rAbs]!.2)
      match absL? with
      | some lIdx =>
        pure (← mkMul c1Lit (← mkPow m1.factors[lIdx]!.1 m1.factors[lIdx]!.2), hR, absSt, absPf)
      | none => pure (c1Lit, hR, absSt, absPf)
    | none =>
      let wantSt := strict && !restSt && m1.coeff < m2.coeff
      let some hC ← proveLitRel? wantSt m1.coeff m2.coeff | return none
      pure (c1Lit, c2Lit, wantSt, hC)
  let (combSt, combPf) ← combineMulRel strict headL headR headSt headPf restL restR restSt restPf
  if strict && !combSt then return none
  bridgeEqRel strict (← monoExpr m1) (← mkMul headL restL) (← mkMul headR restR)
    (← monoExpr m2) combPf

end

/-! ### Tactic entry point -/

/-- Close a nonlinear monotone inequality `lhs ≤ rhs` or `lhs < rhs` on `ℕ` built from `+`, `*`,
`^`, and `/`, using hypotheses in context and optional hint terms `nat_bound [h₁, h₂, …]`. -/
syntax (name := natBoundTac) "nat_bound" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| nat_bound $[ [ $hints,* ] ]?) => withMainContext do
    let g ← getMainGoal
    let target ← instantiateMVars (← g.getType)
    let some (strict, lhs, rhs) ← matchNatRel? target
      | throwError "nat_bound expects a `ℕ` inequality (`≤` or `<`), got{indentExpr target}"
    let hintExprs ← match hints with
      | none => pure #[]
      | some ts => ts.getElems.mapM fun t => elabTerm t none
    let saved ← saveState
    let pf? ← try
      withNewMCtxDepth do
        let innerG ← mkFreshExprSyntheticOpaqueMVar target
        let mut gId ← clearMVarPropHyps innerG.mvarId!
        for i in [:hintExprs.size] do
          let h := hintExprs[i]!
          let hTy ← gId.withContext do instantiateMVars (← inferType h)
          if !hTy.hasExprMVar && (← gId.withContext (isProp hTy)) then
            let (_, gId') ← gId.note (Name.mkSimple s!"_nbHint{i}") h hTy
            gId := gId'
        let res? ← gId.withContext do
          proveRel 4 (← collectNatHyps lhs) strict lhs rhs
        let some pf := res? | return none
        gId.assign pf
        let finalPf ← instantiateMVars innerG
        guard !finalPf.hasExprMVar
        return some finalPf
    catch _ => pure none
    match pf? with
    | some pf => g.assign pf; replaceMainGoal []
    | none =>
      restoreState saved
      throwError "nat_bound could not prove{indentExpr target}"

end Cslib.Tactic.NatBound

end
