/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/Tactic/Linarith/Preprocessing.lean`)

public import CslibFrontier.Init
public import Mathlib.Tactic.Linarith

/-!
# Casting numeric comparisons for `linarith`

A real-valued bound often rests on facts proved in `ℕ`, `ℤ`, `ℚ`, `ℚ≥0`, or `ℝ≥0`:
`hk : k < n`, `hcut : c ≤ a + b`, `hq : q₁ ≤ q₂`, `hr : r₁ < r₂`.
`linarith` casts `ℕ` facts to `ℤ` and no further (and only handles `ℝ≥0` when
`Mathlib.Tactic.Linarith.NNRealPreprocessor` is imported), so a goal in `ℝ` does not see them,
and each one is restated in `ℝ` by hand first:

```lean
have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
have hcut' : (c : ℝ) ≤ a + b := by exact_mod_cast hcut
linarith
```

`cast_linarith` is `linarith` with one more preprocessing step: every comparison in `ℕ`, `ℤ`, `ℚ`,
`ℚ≥0`, or `ℝ≥0` among the hypotheses and the supplied terms is also cast into each ordered field
in which the problem has a comparison (`ℝ≥0` into `ℝ`, and `ℚ` only into fields other than `ℚ`),
and the casts are pushed to the leaves with `push_cast`. A strict comparison `a < b` of natural
numbers or integers is first strengthened to `a + 1 ≤ b`, which the field no longer knows.
`linarith` itself then adds `0 ≤ (x : K)` for each cast natural number `x`. The comparisons
already in the field, the negated goal among them, have their casts pushed to the leaves as well,
so `↑(a + b)` and `↑a + ↑b` are one sum and a `push_cast` before the call is not needed. The
example above becomes `cast_linarith [hk, hcut]`, or with a scoped hypothesis list,
`cast_linarith only [hk, hcut]`.

`cast_nlinarith` is the same step in front of `nlinarith`.

## Main definitions

* `Mathlib.Tactic.Linarith.castToField`: the preprocessor.
* `cast_linarith`, `cast_nlinarith`: `linarith` and `nlinarith` with the preprocessor, taking the
  same arguments (`!`, a configuration, `only`, a list of terms).

## Implementation notes

The fields are the types, other than `ℕ`, `ℤ`, `ℚ≥0`, and `ℝ≥0`, of the comparisons that reach the
preprocessor (the negated goal among them) and that are linearly ordered fields. `ℝ≥0` support
references `NNReal` by constant name so this module does not import `Mathlib.Basic.Real.Basic` or
`Mathlib.Basic.NNReal.Defs`. Original facts are kept by `castToField`, so `linarith`'s own cast to
`ℤ` still applies when `castToField` is used as a standalone preprocessor. When `cast_linarith` or
`cast_nlinarith` runs with the default preprocessor list, it first runs a target-field fast path
producing the exact target-field comparison list without redundant `ℕ → ℤ` lifting, non-target
equalities, or per-fact typeclass synthesis, falling back to the full `linarith` pipeline whenever
needed.

A cast term is compared with the other atoms up to reducible defeq, as in `linarith`. A local
definition `x := (n : ℝ)` made with `set` unfolds at that transparency, so `x` and the cast
`(n : ℝ)` are the same atom.
-/

public meta section

namespace Mathlib.Tactic.Linarith

open Lean Meta Elab Tactic

/-- Non-throwing comparison parser avoiding `observing?` state saves and error formatting. -/
private def parseIneq? (e : Expr) : MetaM (Option (Ineq × Expr × Expr × Expr)) := do
  let e ← if e.hasExprMVar then instantiateMVars e else pure e
  if let some r := matchIneq e.consumeMData then
    return some r
  let e ← whnfR e
  return matchIneq e.consumeMData
where
  matchIneq (e : Expr) : Option (Ineq × Expr × Expr × Expr) :=
    match e.getAppFnArgs with
    | (``Eq, #[α, a, b]) => some (.eq, α, a, b)
    | (``LE.le, #[α, _, a, b]) => some (.le, α, a, b)
    | (``LT.lt, #[α, _, a, b]) => some (.lt, α, a, b)
    | (``GE.ge, #[α, _, a, b]) => some (.le, α, b, a)
    | (``GT.gt, #[α, _, a, b]) => some (.lt, α, b, a)
    | _ => none

/-- Source numeric types that `castToField` lifts into ordered fields. -/
private inductive SrcKind where
  | nat | int | rat | nnrat | nnreal | other
  deriving BEq, Inhabited

private def classifySrcConst (e : Expr) : SrcKind :=
  match e with
  | .const ``Nat _ => .nat
  | .const ``Int _ => .int
  | .const ``Rat _ => .rat
  | .const ``NNRat _ => .nnrat
  | .const `NNReal _ => .nnreal
  | _ => .other

private def classifySrc (α : Expr) : MetaM (SrcKind × Expr) := do
  let k := classifySrcConst α
  if k != .other then return (k, α)
  let α' := (← whnfR α).cleanupAnnotations
  return (classifySrcConst α', α')

/-- Metadata for a linearly ordered target field `K`. -/
private structure FieldInfo where
  type : Expr
  u : Level
  isRat : Bool
  isReal : Bool
  deriving Inhabited

/-- Whether `K` is a linearly ordered field, returning its cached metadata. -/
private def checkOrderedField (K : Expr) : MetaM (Option FieldInfo) := do
  if K.isConstOf ``Nat || K.isConstOf ``Int || K.isConstOf ``NNRat || K.isConstOf `NNReal then
    return none
  if K.isProp || K.isSort || K.isForall then
    return none
  try
    let field ← synthInstance? (← mkAppM ``Field #[K])
    let some _ := field | return none
    let order ← synthInstance? (← mkAppM ``LinearOrder #[K])
    let some _ := order | return none
    let strict ← synthInstance? (← mkAppOptM ``IsStrictOrderedRing #[K, none, none])
    if !strict.isSome then return none
    let u ← getDecLevel K
    let Kw := (← whnfR K).cleanupAnnotations
    return some {
      type := K
      u := u
      isRat := Kw.isConstOf ``Rat
      isReal := Kw.isConstOf `Real
    }
  catch _ => return none

/-- Whether `n` is one of the numeric cast constants pushed by `castToField`. -/
private def isCastConst (n : Name) : Bool :=
  n == ``Nat.cast || n == ``Int.cast || n == ``Rat.cast || n == ``NNRat.cast ||
    n == `NNReal.toReal

/-- Whether `e` may be changed by `push_cast`. Skips bare `fvar` casts (except `Rat.cast` into `ℚ`,
which `Rat.cast_id` eliminates) so already-pushed expressions skip `simp` entirely. -/
private partial def hasPushableCast (isRatTarget : Bool) (e : Expr) : Bool :=
  match e with
  | .letE .. | .proj .. => true
  | .mdata _ b => hasPushableCast isRatTarget b
  | .lam _ t b _ | .forallE _ t b _ =>
    hasPushableCast isRatTarget t || hasPushableCast isRatTarget b
  | .app fn arg =>
    if fn.isLambda then true
    else
      match e.getAppFn with
      | .const n _ =>
        if isCastConst n then
          if n == ``Rat.cast && isRatTarget then true
          else !arg.isFVar
        else
          hasPushableCast isRatTarget fn || hasPushableCast isRatTarget arg
      | _ =>
        hasPushableCast isRatTarget fn || hasPushableCast isRatTarget arg
  | _ => false

/-- Shared lazy `push_cast` state threaded across all simplifications in one preprocessing call. -/
private structure PushCastState where
  ctx? : Option (Simp.Context × Simp.Methods) := none
  state : Simp.State := {}

private def PushCastState.simplify (st : PushCastState) (prop : Expr) :
    MetaM (Simp.Result × PushCastState) := do
  let (ctx, methods, st) ← match st.ctx? with
    | some (c, m) => pure (c, m, st)
    | none =>
      let some ext ← getSimpExtension? `push_cast | throwError "the simp set `push_cast` is missing"
      let ctx ← Simp.mkContext { failIfUnchanged := false } (simpTheorems := #[← ext.getTheorems])
      let methods := Simp.mkDefaultMethodsCore #[]
      pure (ctx, methods, { st with ctx? := some (ctx, methods) })
  let (r, simpSt) ← Simp.mainCore prop ctx st.state methods
  return (r, { st with state := simpSt })

/-- Apply `push_cast` to `pf : prop` (`a rel b`), threading `PushCastState`. When `useFastSkip`
is `true` (used only inside the fallback-guarded fast path), skips `simp` when neither side matches
`hasPushableCast`. Returns `(pf', rel', a', b', st')`. -/
private def pushCastsFast (st : PushCastState) (useFastSkip isRatTarget : Bool)
    (pf prop : Expr) (rel : Ineq) (a b : Expr) :
    MetaM (Expr × Ineq × Expr × Expr × PushCastState) := do
  if useFastSkip && !hasPushableCast isRatTarget a && !hasPushableCast isRatTarget b then
    return (pf, rel, a, b, st)
  try
    let (r, st') ← st.simplify prop
    let (pf', prop') ← Zify.applySimpResultToProp' pf prop r
    if let some (rel', _, a', b') ← parseIneq? prop' then
      return (pf', rel', a', b', st')
    else
      return (pf, rel, a, b, st')
  catch _ =>
    return (pf, rel, a, b, st)

/-- Cached per-field builders for casting numeric comparisons into `K` without per-fact TCI. -/
private structure FieldCasters where
  info : FieldInfo
  nat? : Option (Option (Expr × Expr × Expr × Expr × Expr × Expr)) := none
  int? : Option (Option (Expr × Expr × Expr)) := none
  rat? : Option (Option (Expr × Expr × Expr × Expr × Expr)) := none
  nnrat? : Option (Option (Expr × Expr × Expr × Expr × Expr)) := none
  nnreal? : Option (Option (Expr × Expr)) := none
  deriving Inhabited

private def leFromMonotone (uK : Level) (K mono : Expr) : MetaM Expr := do
  let ty ← whnfR (← inferType mono)
  let args := ty.getAppArgs
  if args.size >= 4 then
    let instPreK := args[3]!
    return mkApp2 (mkConst ``LE.le [uK]) K (mkApp2 (mkConst ``Preorder.toLE [uK]) K instPreK)
  else
    mkAppOptM ``LE.le #[K, none]

private def ltFromStrictMono (uK : Level) (K smono : Expr) : MetaM Expr := do
  let ty ← whnfR (← inferType smono)
  let args := ty.getAppArgs
  if args.size >= 4 then
    let instPreK := args[3]!
    return mkApp2 (mkConst ``LT.lt [uK]) K (mkApp2 (mkConst ``Preorder.toLT [uK]) K instPreK)
  else
    mkAppOptM ``LT.lt #[K, none]

private def FieldCasters.getNat (fc : FieldCasters) :
    MetaM (Option (Expr × Expr × Expr × Expr × Expr × Expr) × FieldCasters) := do
  if let some res := fc.nat? then return (res, fc)
  let K := fc.info.type
  let res ← try
    let natCast ← mkAppOptM ``Nat.cast #[K, none]
    let natMono ← mkAppOptM ``Nat.mono_cast #[K, none, none, none, none]
    let leK ← leFromMonotone fc.info.u K natMono
    let natCastSucc ← mkAppOptM ``Nat.cast_succ #[K, none]
    let succTy ← inferType natCastSucc
    let eqRhs := succTy.bindingBody!.appArg!
    let addK := eqRhs.appFn!.appFn!
    let oneK := eqRhs.appArg!
    pure (some (natCast, natMono, leK, natCastSucc, addK, oneK))
  catch _ => pure none
  return (res, { fc with nat? := some res })

private def FieldCasters.getInt (fc : FieldCasters) :
    MetaM (Option (Expr × Expr × Expr) × FieldCasters) := do
  if let some res := fc.int? then return (res, fc)
  let K := fc.info.type
  let res ← try
    let intCast ← mkAppOptM ``Int.cast #[K, none]
    let intMono ← mkAppOptM ``Int.cast_mono #[K, none, none, none, none]
    let leK ← leFromMonotone fc.info.u K intMono
    pure (some (intCast, intMono, leK))
  catch _ => pure none
  return (res, { fc with int? := some res })

private def FieldCasters.getRat (fc : FieldCasters) :
    MetaM (Option (Expr × Expr × Expr × Expr × Expr) × FieldCasters) := do
  if let some res := fc.rat? then return (res, fc)
  let K := fc.info.type
  let res ← try
    let ratCast ← mkAppOptM ``Rat.cast #[K, none]
    let ratMono ← mkAppOptM ``Rat.cast_mono #[K, none, none, none]
    let ratStrictMono ← mkAppOptM ``Rat.cast_strictMono #[K, none, none, none]
    let leK ← leFromMonotone fc.info.u K ratMono
    let ltK ← ltFromStrictMono fc.info.u K ratStrictMono
    pure (some (ratCast, ratMono, ratStrictMono, leK, ltK))
  catch _ => pure none
  return (res, { fc with rat? := some res })

private def FieldCasters.getNNRat (fc : FieldCasters) :
    MetaM (Option (Expr × Expr × Expr × Expr × Expr) × FieldCasters) := do
  if let some res := fc.nnrat? then return (res, fc)
  let K := fc.info.type
  let res ← try
    let nnratCast ← mkAppOptM ``NNRat.cast #[K, none]
    let nnratMono ← mkAppOptM ``NNRat.cast_mono #[K, none, none, none]
    let nnratStrictMono ← mkAppOptM ``NNRat.cast_strictMono #[K, none, none, none]
    let leK ← leFromMonotone fc.info.u K nnratMono
    let ltK ← ltFromStrictMono fc.info.u K nnratStrictMono
    pure (some (nnratCast, nnratMono, nnratStrictMono, leK, ltK))
  catch _ => pure none
  return (res, { fc with nnrat? := some res })

private def FieldCasters.getNNReal (fc : FieldCasters) :
    MetaM (Option (Expr × Expr) × FieldCasters) := do
  if let some res := fc.nnreal? then return (res, fc)
  let K := fc.info.type
  let res ← try
    let leK ← mkAppOptM ``LE.le #[K, none]
    let ltK ← mkAppOptM ``LT.lt #[K, none]
    pure (some (leK, ltK))
  catch _ => pure none
  return (res, { fc with nnreal? := some res })

private def intOneExpr : Expr :=
  mkApp3 (mkConst ``OfNat.ofNat [Level.zero]) (mkConst ``Int) (mkRawNatLit 1)
    (mkApp (mkConst ``instOfNat) (mkRawNatLit 1))

private def intAddOne (a : Expr) : Expr :=
  mkApp6 (mkConst ``HAdd.hAdd [Level.zero, Level.zero, Level.zero])
    (mkConst ``Int) (mkConst ``Int) (mkConst ``Int)
    (mkApp2 (mkConst ``instHAdd [Level.zero]) (mkConst ``Int) (mkConst ``Int.instAdd))
    a intOneExpr

private def intLe (a b : Expr) : Expr :=
  mkApp4 (mkConst ``LE.le [Level.zero]) (mkConst ``Int) (mkConst ``Int.instLEInt) a b

private def intLt (a b : Expr) : Expr :=
  mkApp4 (mkConst ``LT.lt [Level.zero]) (mkConst ``Int) (mkConst ``Int.instLTInt) a b

/-- Cast a pre-parsed comparison `(kind, rel, a, b, pf)` into `fc.info.type`, pushing casts with
shared `PushCastState`. When `useFastSkip` is `true` (used only inside the fallback-guarded fast
path), skips `simp` when neither side matches `hasPushableCast`. Returns
`(some (pf', rel', a', b'), fc', st')` on success. -/
private def castParsedComparison (fc : FieldCasters) (st : PushCastState) (useFastSkip : Bool)
    (kind : SrcKind) (rel : Ineq) (a b pf : Expr) :
    MetaM (Option (Expr × Ineq × Expr × Expr) × FieldCasters × PushCastState) := do
  let K := fc.info.type
  let uK := fc.info.u
  let uKSort := Level.succ uK
  let uType0 := Level.succ Level.zero
  if kind == .other then return (none, fc, st)
  if kind == .rat && fc.info.isRat then return (none, fc, st)
  if kind == .nnreal && !fc.info.isReal then return (none, fc, st)
  try
    let (built?, fc) ← match kind with
      | .nat =>
        let (some (natCast, natMono, leK, natCastSucc, addK, oneK), fc) ← fc.getNat
          | return (none, fc, st)
        match rel with
        | .eq =>
          let aK := mkApp natCast a
          let bK := mkApp natCast b
          let castPf :=
            mkApp6 (mkConst ``congrArg [uType0, uKSort]) (mkConst ``Nat) K a b natCast pf
          let prop := mkApp3 (mkConst ``Eq [uKSort]) K aK bK
          pure (some (castPf, prop, aK, bK), fc)
        | .le =>
          let aK := mkApp natCast a
          let bK := mkApp natCast b
          let castPf := mkApp3 natMono a b pf
          let prop := mkApp2 leK aK bK
          pure (some (castPf, prop, aK, bK), fc)
        | .lt =>
          let aSucc := mkApp (mkConst ``Nat.succ) a
          let lePf := mkApp3 (mkConst ``Nat.succ_le_of_lt) a b pf
          let monoPf := mkApp3 natMono aSucc b lePf
          let aSuccK := mkApp natCast aSucc
          let aK := mkApp natCast a
          let lhs := mkApp2 addK aK oneK
          let bK := mkApp natCast b
          let lam := Expr.lam `t K (mkApp2 leK (.bvar 0) bK) .default
          let eqProp := mkApp6 (mkConst ``congrArg [uKSort, uType0]) K (mkSort Level.zero)
            aSuccK lhs lam (mkApp natCastSucc a)
          let castPf := mkApp4 (mkConst ``Eq.mp [Level.zero]) (mkApp2 leK aSuccK bK)
            (mkApp2 leK lhs bK) eqProp monoPf
          let prop := mkApp2 leK lhs bK
          pure (some (castPf, prop, lhs, bK), fc)
      | .int =>
        let (some (intCast, intMono, leK), fc) ← fc.getInt | return (none, fc, st)
        match rel with
        | .eq =>
          let aK := mkApp intCast a
          let bK := mkApp intCast b
          let castPf :=
            mkApp6 (mkConst ``congrArg [uType0, uKSort]) (mkConst ``Int) K a b intCast pf
          let prop := mkApp3 (mkConst ``Eq [uKSort]) K aK bK
          pure (some (castPf, prop, aK, bK), fc)
        | .le =>
          let aK := mkApp intCast a
          let bK := mkApp intCast b
          let castPf := mkApp3 intMono a b pf
          let prop := mkApp2 leK aK bK
          pure (some (castPf, prop, aK, bK), fc)
        | .lt =>
          let a1 := intAddOne a
          let iffPf := mkApp2 (mkConst ``Int.add_one_le_iff) a b
          let lePf := mkApp4 (mkConst ``Iff.mpr) (intLe a1 b) (intLt a b) iffPf pf
          let castPf := mkApp3 intMono a1 b lePf
          let a1K := mkApp intCast a1
          let bK := mkApp intCast b
          let prop := mkApp2 leK a1K bK
          pure (some (castPf, prop, a1K, bK), fc)
      | .rat =>
        let (some (ratCast, ratMono, ratStrictMono, leK, ltK), fc) ← fc.getRat
          | return (none, fc, st)
        let aK := mkApp ratCast a
        let bK := mkApp ratCast b
        match rel with
        | .eq =>
          let castPf :=
            mkApp6 (mkConst ``congrArg [uType0, uKSort]) (mkConst ``Rat) K a b ratCast pf
          pure (some (castPf, mkApp3 (mkConst ``Eq [uKSort]) K aK bK, aK, bK), fc)
        | .le =>
          pure (some (mkApp3 ratMono a b pf, mkApp2 leK aK bK, aK, bK), fc)
        | .lt =>
          pure (some (mkApp3 ratStrictMono a b pf, mkApp2 ltK aK bK, aK, bK), fc)
      | .nnrat =>
        let (some (nnratCast, nnratMono, nnratStrictMono, leK, ltK), fc) ← fc.getNNRat
          | return (none, fc, st)
        let aK := mkApp nnratCast a
        let bK := mkApp nnratCast b
        match rel with
        | .eq =>
          let castPf :=
            mkApp6 (mkConst ``congrArg [uType0, uKSort]) (mkConst ``NNRat) K a b nnratCast pf
          pure (some (castPf, mkApp3 (mkConst ``Eq [uKSort]) K aK bK, aK, bK), fc)
        | .le =>
          pure (some (mkApp3 nnratMono a b pf, mkApp2 leK aK bK, aK, bK), fc)
        | .lt =>
          pure (some (mkApp3 nnratStrictMono a b pf, mkApp2 ltK aK bK, aK, bK), fc)
      | .nnreal =>
        let (some (leK, ltK), fc) ← fc.getNNReal | return (none, fc, st)
        let toReal := mkConst `NNReal.toReal
        let aR := mkApp toReal a
        let bR := mkApp toReal b
        match rel with
        | .eq =>
          let castPf := mkApp6 (mkConst ``congrArg [uType0, uType0])
            (mkConst `NNReal) K a b toReal pf
          pure (some (castPf, mkApp3 (mkConst ``Eq [uType0]) K aR bR, aR, bR), fc)
        | .le =>
          let iffPf ← mkAppOptM `NNReal.coe_le_coe #[some a, some b]
          let castPf ← mkAppM ``Iff.mpr #[iffPf, pf]
          pure (some (castPf, mkApp2 leK aR bR, aR, bR), fc)
        | .lt =>
          let iffPf ← mkAppOptM `NNReal.coe_lt_coe #[some a, some b]
          let castPf ← mkAppM ``Iff.mpr #[iffPf, pf]
          pure (some (castPf, mkApp2 ltK aR bR, aR, bR), fc)
      | .other => pure (none, fc)
    let some (castPf, prop, lhs, rhs) := built? | return (none, fc, st)
    let outRel := if (kind == .nat || kind == .int) && rel == .lt then .le else rel
    if useFastSkip && !hasPushableCast fc.info.isRat lhs && !hasPushableCast fc.info.isRat rhs then
      return (some (castPf, outRel, lhs, rhs), fc, st)
    let (r, st') ← st.simplify prop
    let (pf', prop') ← Zify.applySimpResultToProp' castPf prop r
    if let some (rel', _, a', b') ← parseIneq? prop' then
      return (some (pf', rel', a', b'), fc, st')
    else
      return (none, fc, st')
  catch e =>
    trace[linarith] "castToField: could not cast {pf} into {K}: {e.toMessageData}"
    return (none, fc, st)

/--
`castToField` casts every comparison in `ℕ`, `ℤ`, `ℚ`, `ℚ≥0`, or `ℝ≥0` into each linearly ordered
field in which the input has a comparison (`ℝ≥0` into `ℝ`, and `ℚ` only into fields other than
`ℚ`), pushing the casts to the leaves. A strict comparison `a < b` of natural numbers or integers
is cast as `(a : K) + 1 ≤ b`. The original comparisons are kept. The casts in the comparisons of
those fields are pushed to the leaves too, so that `↑(a + b)` and `↑a + ↑b` are the same sum.

Run it after `filterComparisons`, so that negated comparisons are already rewritten, and before
`natToInt`, which adds `0 ≤ (x : K)` for the cast natural numbers `x`.
-/
def castToField : GlobalPreprocessor where
  description := "cast ℕ, ℤ, ℚ, ℚ≥0, and ℝ≥0 comparisons into the ordered fields of the problem"
  transform l := do
    let mut fields : Array FieldCasters := #[]
    let mut seenTypes : Array (Expr × Option Nat) := #[]
    let mut parsed : Array (Expr × Expr × Option (Ineq × SrcKind × Option Nat × Expr × Expr)) :=
      Array.mkEmpty l.length
    for pf in l do
      let prop ← inferType pf
      let prop ← if prop.hasExprMVar then instantiateMVars prop else pure prop
      let some (rel, α, a, b) ← parseIneq? prop
        | parsed := parsed.push (pf, prop, none); continue
      let (srcKind, αNorm) ← classifySrc α
      let mut fieldIdx? : Option Nat := none
      if srcKind == .other || srcKind == .rat then
        let mut found : Option (Option Nat) := none
        for (t, idx?) in seenTypes do
          if t == αNorm then
            found := some idx?
            break
        if found.isNone then
          for (t, idx?) in seenTypes do
            if ← isDefEq t αNorm then
              found := some idx?
              break
        match found with
        | some idx? => fieldIdx? := idx?
        | none =>
          if let some info ← checkOrderedField αNorm then
            let idx := fields.size
            fields := fields.push { info }
            seenTypes := seenTypes.push (αNorm, some idx)
            fieldIdx? := some idx
          else
            seenTypes := seenTypes.push (αNorm, none)
      parsed := parsed.push (pf, prop, some (rel, srcKind, fieldIdx?, a, b))
    if fields.isEmpty then return l
    let mut st : PushCastState := {}
    let mut out : Array Expr := Array.mkEmpty parsed.size
    let mut castable : Array (SrcKind × Ineq × Expr × Expr × Expr) := #[]
    for (pf, prop, info?) in parsed do
      match info? with
      | none => out := out.push pf
      | some (rel, srcKind, fieldIdx?, a, b) =>
        let mut pf' := pf
        let mut rel' := rel
        let mut a' := a
        let mut b' := b
        if let some idx := fieldIdx? then
          let (pNew, rNew, aNew, bNew, st') ←
            pushCastsFast st false fields[idx]!.info.isRat pf prop rel a b
          pf' := pNew
          rel' := rNew
          a' := aNew
          b' := bNew
          st := st'
        out := out.push pf'
        if srcKind != .other then
          castable := castable.push (srcKind, rel', a', b', pf')
    let mut cast : Array Expr := Array.mkEmpty (fields.size * castable.size)
    for i in [:fields.size] do
      let mut fc := fields[i]!
      for (srcKind, rel, a, b, pf) in castable do
        let (res?, fc', st') ← castParsedComparison fc st false srcKind rel a b pf
        fc := fc'
        st := st'
        if let some (pf', _, _, _) := res? then
          cast := cast.push pf'
      fields := fields.set! i fc
    return out.toList ++ cast.toList

/-- Inserts `castToField` before `natToInt` in a list of preprocessors. When `natToInt` is absent,
it goes after `filterComparisons`, which turns negated comparisons into comparisons, or at the
front when that is absent too. -/
private def addCastToField (pps : List GlobalBranchingPreprocessor) :
    List GlobalBranchingPreprocessor :=
  if pps.any (·.name == natToInt.name) then
    pps.flatMap fun pp => if pp.name == natToInt.name then [castToField.branching, pp] else [pp]
  else if pps.any (·.name == filterComparisons.name) then
    pps.flatMap fun pp =>
      if pp.name == filterComparisons.name then [pp, castToField.branching] else [pp]
  else
    castToField.branching :: pps

/-! ### Fast target-field pipeline for `cast_linarith` / `cast_nlinarith` -/

/-- Whether `pps` is the exact default `linarith` preprocessor list. -/
private def isDefaultPreprocessors (pps : List GlobalBranchingPreprocessor) : Bool :=
  match pps with
  | [p1, p2, p3, p4, p5, p6] =>
    p1.name == filterComparisons.name &&
    p2.name == nnrealToReal.name &&
    p3.name == natToInt.name &&
    p4.name == strengthenStrictInt.name &&
    p5.name == compWithZero.name &&
    p6.name == Linarith.cancelDenoms.name
  | _ => false

/-- Cached zero-TCI builders for `compWithZero` and `natCast_nonneg` in target field `K`. -/
private structure FieldOps where
  info : FieldInfo
  subNonpos : Expr
  subNeg : Expr
  subEq : Expr
  subFn : Expr
  zeroK : Expr
  leRel : Expr
  ltRel : Expr
  eqRel : Expr
  natCastNonneg : Expr

private def mkFieldOps? (info : FieldInfo) : MetaM (Option FieldOps) := do
  let K := info.type
  let uK := info.u
  try
    let subNonpos ← mkAppOptM ``Linarith.sub_nonpos_of_le #[K, none, none, none]
    let subNeg ← mkAppOptM ``Linarith.sub_neg_of_lt #[K, none, none, none]
    let subEq ← mkAppOptM ``sub_eq_zero_of_eq #[K, none]
    let natCastNonneg ← mkAppOptM ``Linarith.natCast_nonneg #[K, none, none, none]
    let ty ← inferType subNonpos
    let b2 := ty.bindingBody!.bindingBody!
    let leBody := b2.bindingDomain!
    let resBody := b2.bindingBody!
    let leRel := leBody.appFn!.appFn!
    let zeroK := resBody.appArg!
    let subFn := resBody.appFn!.appArg!.appFn!.appFn!
    let negTy ← inferType subNeg
    let ltBody := negTy.bindingBody!.bindingBody!.bindingDomain!
    let ltRel := ltBody.appFn!.appFn!
    let eqRel := mkApp (mkConst ``Eq [Level.succ uK]) K
    return some {
      info, subNonpos, subNeg, subEq, subFn, zeroK, leRel, ltRel, eqRel, natCastNonneg
    }
  catch _ => return none

/-- Cached zero-TCI builders for nonlinear square and product proofs in field `K`. -/
private structure FieldNlinOps where
  sqNonneg : Expr
  sqPowFn : Expr
  twoNat : Expr
  mulSelfNonneg : Expr
  mulFn : Expr
  instSemiring : Expr
  zeroMulHead : Expr
  mulZeroHead : Expr
  mulPosBase : Expr
  mulNonnegHead : Expr
  mulNonnegTail : Array Expr
  leOfLtBase : Expr

private def mkFieldNlinOps? (ops : FieldOps) : MetaM (Option FieldNlinOps) := do
  let K := ops.info.type
  let uK := ops.info.u
  try
    let sqNonneg ← mkAppOptM ``sq_nonneg #[K, none, none, none, none, none]
    let mulSelfNonneg ← mkAppOptM ``mul_self_nonneg #[K, none, none, none, none, none]
    let mulPosBase ← mkAppOptM ``mul_pos_of_neg_of_neg #[K, none, none, none, none, none, none]
    let leOfLtBase ← mkAppOptM ``le_of_lt #[K, none]
    let sqTy ← inferType sqNonneg
    let sqRhs := sqTy.bindingBody!.appArg!
    let sqPowFn := sqRhs.appFn!.appFn!
    let twoNat := sqRhs.appArg!
    let msTy ← inferType mulSelfNonneg
    let mulFn := msTy.bindingBody!.appArg!.appFn!.appFn!
    let instSemiring := sqNonneg.getAppArgs[1]!
    let (mulNonnegHead, mulNonnegTail) ←
      withLocalDeclD `_a K fun a =>
      withLocalDeclD `_b K fun b => do
        let e ← mkAppOptM ``mul_nonneg_of_nonpos_of_nonpos
          #[K, none, none, some a, some b, none, none, none, none]
        let args := e.getAppArgs
        let head := mkApp3 e.getAppFn args[0]! args[1]! args[2]!
        let tail := #[args[5]!, args[6]!, args[7]!, args[8]!]
        return (head, tail)
    return some {
      sqNonneg, sqPowFn, twoNat, mulSelfNonneg, mulFn, instSemiring
      zeroMulHead := mkApp (mkConst ``Linarith.zero_mul_eq [uK]) K
      mulZeroHead := mkApp (mkConst ``Linarith.mul_zero_eq [uK]) K
      mulPosBase, mulNonnegHead, mulNonnegTail, leOfLtBase
    }
  catch _ => return none

/-- Rearrange a `K`-comparison `pf : a rel b` to `(rel, a - b, pf')` with zero TCI. -/
private def FieldOps.toCompZero (ops : FieldOps) (rel : Ineq) (a b pf : Expr) :
    Ineq × Expr × Expr :=
  let lhs := mkApp2 ops.subFn a b
  let pf' := match rel with
    | .le => mkApp3 ops.subNonpos a b pf
    | .lt => mkApp3 ops.subNeg a b pf
    | .eq => mkApp3 ops.subEq a b pf
  (rel, lhs, pf')

/-- Whether a top-level arithmetic expression in `K` has any denominator that `cancelDenoms`
can actually cancel or rewrite. Avoids calling `CancelDenoms.derive` on purely symbolic divisions
like `x / Real.log n` or divisions inside opaque atoms. -/
private partial def needsCancelDenoms (e : Expr) : Bool :=
  match e.consumeMData.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b])
  | (``HSub.hSub, #[_, _, _, _, a, b])
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
    needsCancelDenoms a || needsCancelDenoms b
  | (``Neg.neg, #[_, _, a]) => needsCancelDenoms a
  | (``HPow.hPow, #[_, _, _, _, a, b]) =>
    if b.nat?.isSome then needsCancelDenoms a else false
  | (``HDiv.hDiv, #[_, _, _, _, a, b])
  | (``Div.div, #[_, _, a, b]) =>
    if needsCancelDenoms a then true
    else if !b.hasFVar then true
    else b.containsConst fun n =>
      n == ``HDiv.hDiv || n == ``Div.div || n == ``Inv.inv || n == ``Neg.neg ||
        n == ``OfScientific.ofScientific
  | (``Inv.inv, #[_, _, a]) =>
    if !a.hasFVar then true
    else a.containsConst fun n =>
      n == ``HDiv.hDiv || n == ``Div.div || n == ``Inv.inv || n == ``Neg.neg ||
        n == ``OfScientific.ofScientific
  | (``OfScientific.ofScientific, _) => true
  | _ => false

/-- Cancel numeric denominators in `pf : lhs rel 0` only when `needsCancelDenoms lhs` holds. -/
private def cancelDenomsFast (rel : Ineq) (lhs pf : Expr) : MetaM (Ineq × Expr × Expr) := do
  unless needsCancelDenoms lhs do return (rel, lhs, pf)
  try
    let pf' ← normalizeDenominatorsLHS pf lhs
    let (rel', lhs') ← parseCompAndExpr (← inferType pf')
    return (rel', lhs', pf')
  catch _ =>
    return (rel, lhs, pf)

/-- Collect all `Nat.cast` arguments `n` appearing in top-level arithmetic of `e` (matching
`Mathlib.Tactic.Linarith.getNatComparisons` for target `K`). -/
private partial def collectNatCastArgs (e : Expr) (acc : Array Expr) : Array Expr :=
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``Nat.cast, #[_, _, n]) => acc.push n
  | (``HAdd.hAdd, #[_, _, _, _, a, b])
  | (``HMul.hMul, #[_, _, _, _, a, b])
  | (``HSub.hSub, #[_, _, _, _, a, b]) =>
    collectNatCastArgs b (collectNatCastArgs a acc)
  | (``Neg.neg, #[_, _, a]) => collectNatCastArgs a acc
  | _ => acc

/-- Collect all `NNReal.toReal` arguments `x` appearing in top-level arithmetic of `e`. -/
private partial def collectNNRealArgs (e : Expr) (acc : Array Expr) : Array Expr :=
  match e with
  | .app (.const `NNReal.toReal _) x => acc.push x
  | _ =>
    match e.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b])
    | (``HMul.hMul, #[_, _, _, _, a, b])
    | (``HSub.hSub, #[_, _, _, _, a, b]) =>
      collectNNRealArgs b (collectNNRealArgs a acc)
    | (``HDiv.hDiv, #[_, _, _, _, a, _]) => collectNNRealArgs a acc
    | (``Neg.neg, #[_, _, a]) => collectNNRealArgs a acc
    | _ => acc

/-- Fast zero-TCI square collection over type `K` (mirrors `findSquares`). -/
private partial def findSquaresK (K : Expr) (s : Std.TreeSet (Nat × Bool) lexOrd.compare)
    (e : Expr) : AtomM (Std.TreeSet (Nat × Bool) lexOrd.compare) := do
  if e.hasLooseBVars then return s
  match e.getAppFnArgs with
  | (``HPow.hPow, #[α, _, _, _, a, b]) =>
    match b.numeral? with
    | some 2 =>
      if α == K || (← isDefEq α K) then
        let s ← findSquaresK K s a
        let (ai, _) ← AtomM.addAtom a
        return s.insert (ai, true)
      else
        e.foldlM (findSquaresK K) s
    | _ => e.foldlM (findSquaresK K) s
  | (``HMul.hMul, #[α, _, _, _, a, b]) =>
    if α == K || (← isDefEq α K) then
      let (ai, _) ← AtomM.addAtom a
      let (bi, _) ← AtomM.addAtom b
      if ai == bi then
        let s ← findSquaresK K s a
        return s.insert (ai, false)
      else
        e.foldlM (findSquaresK K) s
    else
      e.foldlM (findSquaresK K) s
  | _ => e.foldlM (findSquaresK K) s

/-- Zero-TCI square proofs `0 - x^2 ≤ 0` and `0 - x*x ≤ 0` for `K`-squares occurring in `comps`. -/
private def mkSquareProofsK (ops : FieldOps) (nops : FieldNlinOps)
    (comps : Array (Ineq × Expr × Expr)) : MetaM (Array (Ineq × Expr × Expr)) := do
  let K := ops.info.type
  let sqs ← AtomM.run .reducible do
    let mut s : Std.TreeSet (Nat × Bool) lexOrd.compare := ∅
    for (_, lhs, _) in comps do
      s ← findSquaresK K s lhs
    let atoms := (← get).atoms
    return s.toList.map fun (i, isSq) => (atoms[i]!, isSq)
  let mut out : Array (Ineq × Expr × Expr) := Array.mkEmpty sqs.length
  for (x, isSq) in sqs do
    if isSq then
      let xSq := mkApp2 nops.sqPowFn x nops.twoNat
      let pf := mkApp nops.sqNonneg x
      out := out.push (ops.toCompZero .le ops.zeroK xSq pf)
    else
      let xx := mkApp2 nops.mulFn x x
      let pf := mkApp nops.mulSelfNonneg x
      out := out.push (ops.toCompZero .le ops.zeroK xx pf)
  return out

/-- Zero-TCI pairwise product proof for `(relA, a, pfA)` and `(relB, b, pfB)` in `K`. -/
private def mkProductProofK (ops : FieldOps) (nops : FieldNlinOps)
    (relA : Ineq) (a pfA : Expr) (relB : Ineq) (b pfB : Expr) : Expr :=
  let relFn (r : Ineq) : Expr :=
    match r with | .eq => ops.eqRel | .le => ops.leRel | .lt => ops.ltRel
  match relA, relB with
  | .eq, _ =>
    mkAppN nops.zeroMulHead #[relFn relB, nops.instSemiring, a, b, pfA, pfB]
  | _, .eq =>
    mkAppN nops.mulZeroHead #[relFn relA, nops.instSemiring, a, b, pfA, pfB]
  | .lt, .lt =>
    let ab := mkApp2 nops.mulFn a b
    let posPf := mkApp4 nops.mulPosBase a b pfA pfB
    mkApp3 ops.subNeg ops.zeroK ab posPf
  | .lt, .le =>
    let ab := mkApp2 nops.mulFn a b
    let aLe := mkApp3 nops.leOfLtBase a ops.zeroK pfA
    let nnPf := mkAppN nops.mulNonnegHead
      (#[a, b] ++ nops.mulNonnegTail ++ #[aLe, pfB])
    mkApp3 ops.subNonpos ops.zeroK ab nnPf
  | .le, .lt =>
    let ab := mkApp2 nops.mulFn a b
    let bLe := mkApp3 nops.leOfLtBase b ops.zeroK pfB
    let nnPf := mkAppN nops.mulNonnegHead
      (#[a, b] ++ nops.mulNonnegTail ++ #[pfA, bLe])
    mkApp3 ops.subNonpos ops.zeroK ab nnPf
  | .le, .le =>
    let ab := mkApp2 nops.mulFn a b
    let nnPf := mkAppN nops.mulNonnegHead
      (#[a, b] ++ nops.mulNonnegTail ++ #[pfA, pfB])
    mkApp3 ops.subNonpos ops.zeroK ab nnPf

/-- Zero-TCI upper-triangular product proofs over `xs`. -/
private def mkAllProductsK (ops : FieldOps) (nops : FieldNlinOps)
    (xs : Array (Ineq × Expr × Expr)) : Array Expr := Id.run do
  let n := xs.size
  let mut out : Array Expr := Array.mkEmpty (n * (n + 1) / 2)
  for i in [:n] do
    let (rA, a, pfA) := xs[i]!
    for j in [i:n] do
      let (rB, b, pfB) := xs[j]!
      out := out.push (mkProductProofK ops nops rA a pfA rB b pfB)
  return out

/-- Pre-classified candidate hypothesis relevant to target field `K`. -/
private structure CandHyp where
  pf : Expr
  prop : Expr
  rel : Ineq
  a : Expr
  b : Expr
  kind : SrcKind -- `.other` means already in `K`; otherwise castable source type
  deriving Inhabited

/-- Split conjunctions with zero-TCI `And.left` / `And.right` and keep only comparisons in `K` or
castable numeric source types, preserving exact original order (separating `K`-native comparisons
first, then castable comparisons, matching `castToField`). -/
private partial def collectCandHyps (info : FieldInfo) (splitConj : Bool)
    (hyps : List Expr) : MetaM (Array CandHyp × Array CandHyp) := do
  let mut nativeK : Array CandHyp := Array.mkEmpty hyps.length
  let mut castable : Array CandHyp := #[]
  let mut stack : List (Expr × Expr) := []
  for h in hyps do
    let ty ← inferType h
    let ty ← if ty.hasExprMVar then instantiateMVars ty else pure ty
    stack := (h, ty) :: stack
  let mut work := stack.reverse
  while !work.isEmpty do
    match work with
    | [] => break
    | (h, ty) :: rest =>
      work := rest
      let ty' := ty.consumeMData
      if splitConj && ty'.isAppOfArity ``And 2 then
        let p := ty'.appFn!.appArg!
        let q := ty'.appArg!
        let hl := mkApp3 (mkConst ``And.left) p q h
        let hr := mkApp3 (mkConst ``And.right) p q h
        work := (hl, p) :: (hr, q) :: work
        continue
      let (h, ty, parsed?) ← match ty'.not? with
        | some inner =>
          match ← parseIneq? inner with
          | some (.le, _, _, _) =>
            try
              let h' ← mkAppM ``lt_of_not_ge #[h]
              let ty' ← inferType h'
              pure (h', ty', ← parseIneq? ty')
            catch _ => pure (h, ty, none)
          | some (.lt, _, _, _) =>
            try
              let h' ← mkAppM ``le_of_not_gt #[h]
              let ty' ← inferType h'
              pure (h', ty', ← parseIneq? ty')
            catch _ => pure (h, ty, none)
          | _ => pure (h, ty, none)
        | none => pure (h, ty, ← parseIneq? ty)
      let some (rel, α, a, b) := parsed? | continue
      let (srcKind, αNorm) ← classifySrc α
      if αNorm == info.type then
        nativeK := nativeK.push { pf := h, prop := ty, rel, a, b, kind := .other }
      else if srcKind != .other then
        if srcKind == .rat && info.isRat then
          nativeK := nativeK.push { pf := h, prop := ty, rel, a, b, kind := .other }
        else if srcKind == .nnreal && !info.isReal then
          continue
        else
          castable := castable.push { pf := h, prop := ty, rel, a, b, kind := srcKind }
      else if ← isDefEq αNorm info.type then
        nativeK := nativeK.push { pf := h, prop := ty, rel, a, b, kind := .other }
  return (nativeK, castable)

/-- Build `0 ≤ (n : K)` proofs (and `0 ≤ (x : ℝ)` when `NNRealPreprocessor` is imported) for
atoms occurring in comparison endpoint pairs `termPairs`, with structural deduplication. -/
private def mkNonnegProofsK (ops : FieldOps) (termPairs : Array (Expr × Expr)) :
    MetaM (Array (Ineq × Expr × Expr)) := do
  let mut natArgs : Array Expr := #[]
  let mut seenNat : Std.HashSet Expr := {}
  let useNNReal := ops.info.isReal &&
    (← getEnv).contains `Mathlib.Tactic.Linarith.mkToRealNonnegProof?
  let mut nnrealArgs : Array Expr := #[]
  let mut seenNNReal : Std.HashSet Expr := {}
  for (a, b) in termPairs do
    for n in collectNatCastArgs b (collectNatCastArgs a #[]) do
      if !seenNat.contains n then
        seenNat := seenNat.insert n
        natArgs := natArgs.push n
    if useNNReal then
      for x in collectNNRealArgs b (collectNNRealArgs a #[]) do
        if !seenNNReal.contains x then
          seenNNReal := seenNNReal.insert x
          nnrealArgs := nnrealArgs.push x
  let mut out : Array (Ineq × Expr × Expr) := Array.mkEmpty (natArgs.size + nnrealArgs.size)
  if !natArgs.isEmpty then
    let nnTy ← inferType ops.natCastNonneg
    let natCastFn := nnTy.bindingBody!.appArg!.appFn!
    for n in natArgs do
      let pf := mkApp ops.natCastNonneg n
      out := out.push (ops.toCompZero .le ops.zeroK (mkApp natCastFn n) pf)
  if !nnrealArgs.isEmpty then
    let toReal := mkConst `NNReal.toReal
    for x in nnrealArgs do
      if let some pf ← observing? (mkAppM `NNReal.coe_nonneg #[x]) then
        out := out.push (ops.toCompZero .le ops.zeroK (mkApp toReal x) pf)
  return out

/-- Deduplicate `Expr.fvar` entries while preserving exact order and keeping all non-fvar terms. -/
private def dedupFVarHyps (excluded : Std.HashSet FVarId) (hyps : List Expr) : List Expr :=
  Id.run do
    let mut seen := excluded
    let mut out : Array Expr := Array.mkEmpty hyps.length
    for h in hyps do
      match h.fvarId? with
      | some id =>
        if !seen.contains id then
          seen := seen.insert id
          out := out.push h
      | none =>
        out := out.push h
    return out.toList

/-- Solve one or two `False` goals `(g, goalVar?)` over target ordered field `K`, preserving the
exact target-field hypothesis list and order of `castToField` + `linarith` while skipping all
`ℕ → ℤ` lifting, non-target equalities, duplicate local `fvar`s, and per-fact TCI. -/
private def solveFieldGoals (cfg : LinarithConfig) (nonlinear : Bool) (only : Bool)
    (args : List Expr) (info : FieldInfo) (goals : List (MVarId × Option Expr)) : MetaM Bool := do
  let some ops ← mkFieldOps? info | return false
  let nops? ← if nonlinear then mkFieldNlinOps? ops else pure none
  let (g0, _) :: _ := goals | return false
  g0.withContext do
    let goalFVars : Std.HashSet FVarId :=
      goals.foldl (init := {}) fun s (_, v?) =>
        match v?.bind (·.fvarId?) with | some id => s.insert id | none => s
    let rawHyps : List Expr ←
      if only then
        pure (dedupFVarHyps goalFVars args)
      else
        pure (dedupFVarHyps goalFVars ((← getLocalHyps).toList ++ args))
    let (nativeK, castable) ← collectCandHyps info cfg.splitHypotheses rawHyps
    let mut fc : FieldCasters := { info }
    let mut pushSt : PushCastState := {}
    let mut sharedComps : Array (Ineq × Expr × Expr) := Array.mkEmpty (nativeK.size + castable.size)
    let mut sharedTerms : Array (Expr × Expr) := Array.mkEmpty (nativeK.size + castable.size)
    -- Push casts in native `K` hypotheses first (exact `castToField` order).
    for c in nativeK do
      let (pf', rel', a', b', st') ← pushCastsFast pushSt true info.isRat c.pf c.prop c.rel c.a c.b
      pushSt := st'
      let (r0, lhs0, pf0) := ops.toCompZero rel' a' b' pf'
      let (r1, lhs1, pf1) ← cancelDenomsFast r0 lhs0 pf0
      sharedComps := sharedComps.push (r1, lhs1, pf1)
      sharedTerms := sharedTerms.push (a', b')
    -- Append cast comparisons from `ℕ`, `ℤ`, `ℚ`, `ℚ≥0`, `ℝ≥0` (exact `castToField` order).
    for c in castable do
      let (res?, fc', st') ← castParsedComparison fc pushSt true c.kind c.rel c.a c.b c.pf
      fc := fc'
      pushSt := st'
      if let some (pf', rel', a', b') := res? then
        let (r0, lhs0, pf0) := ops.toCompZero rel' a' b' pf'
        let (r1, lhs1, pf1) ← cancelDenomsFast r0 lhs0 pf0
        sharedComps := sharedComps.push (r1, lhs1, pf1)
        sharedTerms := sharedTerms.push (a', b')
    for (g, v?) in goals do
      let (gComp?, gTerms?) ← match v? with
        | none => pure (none, none)
        | some v =>
          let vProp ← inferType v
          let vProp ← if vProp.hasExprMVar then instantiateMVars vProp else pure vProp
          let some (rel0, _, a0, b0) ← parseIneq? vProp | return false
          let (vPf', rel', a', b', st') ← pushCastsFast pushSt true info.isRat v vProp rel0 a0 b0
          pushSt := st'
          let (r0, lhs0, pf0) := ops.toCompZero rel' a' b' vPf'
          let (r1, lhs1, pf1) ← cancelDenomsFast r0 lhs0 pf0
          pure (some (r1, lhs1, pf1), some (a', b'))
      let allTerms := match gTerms? with | some p => #[p] ++ sharedTerms | none => sharedTerms
      let baseComps := match gComp? with | some c => #[c] ++ sharedComps | none => sharedComps
      if baseComps.isEmpty then return false
      let nonnegs ← mkNonnegProofsK ops allTerms
      let allBase := nonnegs ++ baseComps
      let finalPfs : List Expr ←
        if !nonlinear then
          pure (allBase.toList.map (·.2.2))
        else
          let some nops := nops? | return false
          let sqComps ← mkSquareProofsK ops nops allBase
          let sqAndBase := sqComps ++ allBase
          let prods := mkAllProductsK ops nops sqAndBase
          pure ((sqAndBase.toList.map (·.2.2)) ++ prods.toList)
      let ok ← g.withContext do
        try
          let (pf, _) ← proveFalseByLinarith cfg.transparency cfg.oracle cfg.discharger g finalPfs
          g.assign pf
          (Expr.mvar g).ensureHasNoMVars
          return true
        catch _ =>
          return false
      if !ok then return false
    return true

/-- Find the first linearly ordered field appearing in comparison hypotheses `hyps` (checking
`args` first, then locals, descending through conjunctions). Used for `False` / `exfalso` goals. -/
private partial def findFirstOrderedField (hyps : List Expr) : MetaM (Option FieldInfo) := do
  let mut seen : Array Expr := #[]
  let mut work : List Expr := []
  for h in hyps do
    let ty ← inferType h
    let ty ← if ty.hasExprMVar then instantiateMVars ty else pure ty
    work := ty :: work
  work := work.reverse
  while !work.isEmpty do
    match work with
    | [] => break
    | ty :: rest =>
      work := rest
      let ty0 := ty.consumeMData
      if ty0.isAppOfArity ``And 2 then
        work := ty0.appFn!.appArg! :: ty0.appArg! :: work
        continue
      let ty' := match ty0.not? with | some p => p | none => ty0
      let some (_, α, _, _) ← parseIneq? ty' | continue
      let (srcKind, αNorm) ← classifySrc α
      if srcKind != .other && srcKind != .rat then continue
      if seen.any (· == αNorm) then continue
      seen := seen.push αNorm
      if let some info ← checkOrderedField αNorm then
        return some info
  return none

/-- Target-field fast path for `cast_linarith` / `cast_nlinarith`. Returns `true` iff it closed `g`.
Falls back cleanly (restoring exact state) whenever the goal uses non-default preprocessors or
requires a contradiction in another type. -/
private def tryFastCastLinarith (nonlinear : Bool) (only : Bool) (args : List Expr)
    (cfg : LinarithConfig) (g : MVarId) : MetaM Bool := do
  if cfg.splitNe || !isDefaultPreprocessors cfg.preprocessors then
    return false
  let st0 ← saveState
  try
    let ok ← g.withContext do
      let target ← whnfR (← instantiateMVars (← g.getType))
      if let some (K, _, _) := target.eq? then
        let some info ← checkOrderedField K | return false
        let some [g₁, g₂] ← try? (g.apply (← mkConst' ``eq_of_not_lt_of_not_gt)) | return false
        let (some (_, v₁), g₁') ← applyContrLemma g₁ | return false
        let (some (_, v₂), g₂') ← applyContrLemma g₂ | return false
        solveFieldGoals cfg nonlinear only args info [(g₁', some v₁), (g₂', some v₂)]
      else
        match ← applyContrLemma g with
        | (some (K, v), g') =>
          let some info ← checkOrderedField K | return false
          solveFieldGoals cfg nonlinear only args info [(g', some v)]
        | (none, g') =>
          let isFalse := target.isFalse
          if !isFalse && !cfg.exfalso then return false
          let g'' ← if isFalse then pure g' else g'.exfalso
          g''.withContext do
            let probe ← if only then pure args else pure (args ++ (← getLocalHyps).toList)
            let some info ← findFirstOrderedField probe | return false
            solveFieldGoals cfg nonlinear only args info [(g'', none)]
    if ok then
      return true
    else
      st0.restore
      return false
  catch _ =>
    st0.restore
    return false

end Mathlib.Tactic.Linarith

namespace Mathlib.Tactic

open Lean Elab Tactic Linarith

/--
`cast_linarith` is `linarith` that also uses comparisons in `ℕ`, `ℤ`, `ℚ`, `ℚ≥0`, and `ℝ≥0`
among its hypotheses, cast into the ordered field of the goal (`ℝ≥0` into `ℝ`). A strict
comparison `a < b` of naturals or integers is used as `(a : K) + 1 ≤ b`. The casts in the goal
and in the hypotheses in the field are pushed to the leaves.

```lean
example (k n : ℕ) (x : ℝ) (hk : k < n) (hx : x ≤ k) : x + 1 ≤ n := by
  cast_linarith [hk]
```

It takes the arguments of `linarith`: `cast_linarith!`, a configuration, `only` and a list of
terms. Each cast fact costs a `push_cast` call; `cast_linarith only [...]` casts only the listed
facts.
-/
syntax (name := castLinarith) "cast_linarith" "!"? linarithArgsRest : tactic

/-- `cast_nlinarith` is `nlinarith` with the preprocessing of `cast_linarith`: comparisons in `ℕ`,
`ℤ`, `ℚ`, `ℚ≥0`, and `ℝ≥0` are also cast into the ordered field of the goal. -/
syntax (name := castNlinarith) "cast_nlinarith" "!"? linarithArgsRest : tactic

@[tactic_alt castLinarith] macro "cast_linarith!" rest:linarithArgsRest : tactic =>
  `(tactic| cast_linarith ! $rest:linarithArgsRest)

@[tactic_alt castNlinarith] macro "cast_nlinarith!" rest:linarithArgsRest : tactic =>
  `(tactic| cast_nlinarith ! $rest:linarithArgsRest)

/-- Runs `linarith`, or `nlinarith` when `nonlinear`, with `castToField` among its
preprocessors. The other arguments are those of the `linarith` syntax. -/
private def evalCastLinarith (nonlinear : Bool) (bang : Bool)
    (cfg : TSyntax ``Parser.Tactic.optConfig) (only : Bool) (args : Array Term) :
    TacticM Unit := withMainContext do
  let args ← args.mapM (elabTermWithoutNewMVars `cast_linarith)
  let cfg := (← elabLinarithConfig cfg).updateReducibility bang
  commitIfNoEx do
    liftMetaFinishingTactic fun g => do
      if ← tryFastCastLinarith nonlinear only args.toList cfg g then
        return
      let pps := addCastToField cfg.preprocessors
      let cfg := { cfg with preprocessors := if nonlinear then pps.concat nlinarithExtras else pps }
      Linarith.linarith only args.toList cfg g

elab_rules : tactic
  | `(tactic| cast_linarith $[!%$bang]? $cfg:optConfig $[only%$o]? $[[$args,*]]?) =>
    evalCastLinarith false bang.isSome cfg o.isSome ((args.map (·.getElems)).getD #[])
  | `(tactic| cast_nlinarith $[!%$bang]? $cfg:optConfig $[only%$o]? $[[$args,*]]?) =>
    evalCastLinarith true bang.isSome cfg o.isSome ((args.map (·.getElems)).getD #[])

end Mathlib.Tactic
