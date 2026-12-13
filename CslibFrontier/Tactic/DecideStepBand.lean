/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.StepBandCertificate
public meta import Lean.Elab.Tactic
public meta import CslibFrontier.Tactic.KernelExplain

/-!
# Checking step-band claims by the kernel, with a reason on failure

Claims about step-response bands (`Cslib.LinearAlgebra.StepBandCert.check`,
`Cslib.LinearAlgebra.StepBand.settles`, `Cslib.LinearAlgebra.StepBand.maxLe`) are proved by
`decide +kernel`. When such a claim is false, the kernel evaluates it to `false` and rejects the
proof, but `decide` then explains the failure by reducing the claim again with the elaborator's
`whnf`, which cannot unfold rational arithmetic (`Rat.div` normalizes by `Nat.gcd`, defined by
well-founded recursion). So the message says "failed to reduce to `true` or `false`" and shows a
stuck comparison of numerators, as if the claim were undecidable, and it says nothing about which
row or check failed.

The tactic `decide_step_band` proves a goal by `decide +kernel`. Its proof is that of
`decide +kernel`, and what it trusts is the same. Only when `decide +kernel` fails does it
evaluate the conjuncts of the goal with the kernel's weak head normalization
(`Cslib.Tactic.KernelExplain.kernelWhnf`, during elaboration, without compiled evaluation),
in order. For the first conjunct that is `false` it reports why:

* an acceptance claim `c.check G v o band = true`: the first failed check before the rows
  (`StepBandCert.headChecks`), or the first rejected check of the rows
  (`StepBandCert.rowChecks`): a step or the last row, with its row, time interval and bounds,
  and the first failed check of `StepBandCert.stepChecks` or `StepBandCert.tailChecks` with both
  sides of its comparison;
* `band.settles yf ε Ts = true`: the first row of `StepBand.spans` that fails
  `StepBand.settlesRow`, with its interval and bounds;
* `band.maxLe M = true`: the first row that fails `StepBand.maxLeRow`;
* any other false conjunct, including a comparison with `false`: that the kernel evaluates it
  to `false`.

The explanations walk the checker's own lists of checks, with the names stored in them, so they
cannot drift from what the checker accepts. If a conjunct before the first false one, or a check
before the first failed one, does not reduce to `true` or `false` (for example because it
mentions an opaque constant), `decide`'s own message is kept: its stuck term is the better
explanation.

## Main definitions

* `Cslib.Tactic.decideStepBand`: the tactic `decide_step_band`.
-/

public meta section

namespace Cslib.Tactic.DecideStepBand

open Lean Meta Elab Tactic
open Cslib.Tactic.KernelExplain (kernelWhnf stringOf withExplanation)

/-- The value of a closed natural number term, reduced by the kernel. -/
private partial def natOf (e : Expr) : MetaM (Option ℕ) := do
  let e ← kernelWhnf e
  if let some k := e.rawNatLit? then return some k
  match_expr e with
  | Nat.succ x => return (← natOf x).map (· + 1)
  | Nat.zero => return some 0
  | _ => return none

/-- The value of a closed integer term, reduced by the kernel. -/
private def intOf (e : Expr) : MetaM (Option Int) := do
  match_expr ← kernelWhnf e with
  | Int.ofNat k => return (← natOf k).map Int.ofNat
  | Int.negSucc k => return (← natOf k).map Int.negSucc
  | _ => return none

/-- The numerator and denominator of a closed rational term, reduced by the kernel. -/
private def ratOf (e : Expr) : MetaM (Option (Int × ℕ)) := do
  let some a ← intOf (mkApp (mkConst ``Rat.num) e) | return none
  let some b ← natOf (mkApp (mkConst ``Rat.den) e) | return none
  return some (a, b)

/-- The value of a closed Boolean term, reduced by the kernel; `none` if it is stuck. -/
private def boolOf (e : Expr) : MetaM (Option Bool) := do
  let e ← kernelWhnf e
  if e.isConstOf ``Bool.true then return some true
  if e.isConstOf ``Bool.false then return some false
  return none

/-- A closed list term reduced by the kernel to `[]` (`some none`) or to `x :: t`
(`some (some (x, t))`); `none` if it is stuck. -/
private def unconsOf (e : Expr) : MetaM (Option (Option (Expr × Expr))) := do
  match_expr ← kernelWhnf e with
  | List.nil _ => return some none
  | List.cons _ x t => return some (some (x, t))
  | _ => return none

/-- The length of a closed list term, reduced by the kernel (at most `fuel` elements). -/
private partial def lengthOf (fuel : ℕ) (e : Expr) : MetaM (Option ℕ) := do
  match ← unconsOf e with
  | some none => return some 0
  | some (some (_, t)) =>
    if fuel = 0 then return none
    return (← lengthOf (fuel - 1) t).map (· + 1)
  | none => return none

/-- The first element of the closed list term `e` for which `ok` is `false`, with its index, in
the order of the list. `none` if there is none, or if the list or `ok` of an earlier element
does not reduce. -/
private partial def firstFailing (ok : Expr → MetaM (Option Bool)) (e : Expr) (k : ℕ := 0) :
    MetaM (Option (ℕ × Expr)) := do
  let some (some (x, t)) ← unconsOf e | return none
  match ← ok x with
  | some true => firstFailing ok t (k + 1)
  | some false => return some (k, x)
  | none => return none

/-- A positive natural number as a float with a binary exponent, so that large numbers do not
overflow. -/
private def natFloat (k : ℕ) : Float × Int :=
  let s := k.log2 - 60
  (Float.ofNat (k >>> s), s)

/-- A rational `a / b` as text: exact when short, and otherwise a decimal approximation that
starts with `≈`. The exact fraction is kept when the approximation is outside the normal range of
floats, where it would print as infinite, `NaN` or zero. -/
private def showRat (q : Int × ℕ) : String := Id.run do
  let (a, b) := q
  let exact := if b = 1 then s!"{a}" else s!"{a}/{b}"
  if exact.length ≤ 24 || a = 0 then return exact
  let (x, i) := natFloat a.natAbs
  let (y, j) := natFloat b
  let f := (x / y).scaleB (i - j)
  if !f.isFinite || f < 2.2250738585072014e-308 then return exact
  let e := (Float.log10 f).floor
  let body := if -3 ≤ e && e ≤ 5 then s!"{f}" else s!"{f / Float.pow 10 e}e{e.toInt64}"
  return s!"≈ {if a < 0 then "-" else ""}{body}"

/-- A closed rational term as text, or the term itself if the kernel does not reduce it. -/
private def describeRat (e : Expr) : MetaM MessageData := do
  return match ← ratOf e with
    | some q => m!"{showRat q}"
    | none => m!"{e}"

/-- A named closed rational term: `name = value`, or `name ≈ value`. -/
private def describeNamed (name : String) (e : Expr) : MetaM MessageData := do
  if name == "0" then return m!"0"
  return match ← ratOf e with
    | some q => let v := showRat q; if v.startsWith "≈" then m!"{name} {v}" else m!"{name} = {v}"
    | none => m!"{name} = {e}"

/-- The row `r` of a band, with the time `next` at which its interval ends (`none` for the last
row), as text: its index and interval, and its bounds `[lo, hi]`. -/
private def describeRow (k : ℕ) (r : Expr) (next : Option Expr) :
    MetaM (MessageData × MessageData) := do
  let field (f : Name) := describeRat (mkApp (mkConst f) r)
  let t ← field ``Cslib.LinearAlgebra.BandRow.t
  let span ← match next with
    | some t' => pure m!"on [{t}, {← describeRat t'}]"
    | none => pure m!"from t = {t} on"
  return (m!"row {k} ({span})",
    m!"[{← field ``Cslib.LinearAlgebra.BandRow.lo}, {← field ``Cslib.LinearAlgebra.BandRow.hi}]")

/-- An element `(r, e)` of `StepBand.spans`, reduced by the kernel: the row and the time at which
its interval ends. -/
private def spanOf (x : Expr) : MetaM (Option (Expr × Option Expr)) := do
  let_expr Prod.mk _ _ r e := (← kernelWhnf x) | return none
  match_expr ← kernelWhnf e with
  | Option.some _ t => return some (r, some t)
  | Option.none _ => return some (r, none)
  | _ => return none

/-- The first check of a list of `StepBandCert.Check` terms that does not hold
(`StepBandCert.Check.holds`), described with what it requires and the names of the sides of its
comparison, all read from the check. -/
private def firstFailedCheck (checks : Expr) : MetaM (Option MessageData) := do
  let some (_, x) ← firstFailing
      (fun x => boolOf (mkApp (mkConst ``Cslib.LinearAlgebra.StepBandCert.Check.holds) x)) checks
    | return none
  let_expr Cslib.LinearAlgebra.StepBandCert.Check.mk what lhs rhs cmp := (← kernelWhnf x)
    | return none
  let_expr Cslib.LinearAlgebra.StepBandCert.Comparison.mk l r strict :=
      (← kernelWhnf (mkApp cmp (mkConst ``Unit.unit))) | return none
  let some what ← stringOf 1000 what | return none
  let some lhs ← stringOf 1000 lhs | return none
  let some rhs ← stringOf 1000 rhs | return none
  let rel := if (← boolOf strict) == some true then "<" else "≤"
  return some m!"{what}, but {← describeNamed lhs l} is not {rel} {← describeNamed rhs r}"

/-- Why `c.check G v o band` is `false`, from the arguments of `StepBandCert.check`: the first
failed check of `StepBandCert.headChecks`, and then of `StepBandCert.rowChecks`, whose checks
are those of `StepBandCert.rowsOk` (`StepBandCert.rowsOk_eq_all`). -/
private def explainCheck (args : Array Expr) : MetaM (Option MessageData) := do
  let #[n, m, p, c, G, v, o, band] := args | return none
  let heads :=
    mkAppN (mkConst ``Cslib.LinearAlgebra.StepBandCert.headChecks) #[n, m, p, c, G, v, band]
  if let some (_, h) ← firstFailing (fun h => do
      let_expr Prod.mk _ _ _ f := (← kernelWhnf h) | return none
      boolOf (mkApp f (mkConst ``Unit.unit))) heads then
    let_expr Prod.mk _ _ what _ := (← kernelWhnf h) | return none
    let some what ← stringOf 1000 what | return none
    return some m!"the step-band certificate is rejected: {what}"
  let rows := mkApp (mkConst ``Cslib.LinearAlgebra.StepBand.rows) band
  let pts := mkApp (mkConst ``Cslib.LinearAlgebra.StepBandCert.points) c
  let some (k, x) ← firstFailing
      (fun x => boolOf (mkAppN (mkConst ``Cslib.LinearAlgebra.StepBandCert.RowCheck.holds)
        #[n, m, p, c, G, v, o, x]))
      (mkApp2 (mkConst ``Cslib.LinearAlgebra.StepBandCert.rowChecks) rows pts)
    | return none
  match_expr ← kernelWhnf x with
  | Cslib.LinearAlgebra.StepBandCert.RowCheck.step b b' q q' =>
    let some msg ← firstFailedCheck (mkAppN (mkConst ``Cslib.LinearAlgebra.StepBandCert.stepChecks)
        #[n, m, p, c, G, v, o, b, b', q, q'])
      | return none
    let (row, bounds) ←
      describeRow k b (some (mkApp (mkConst ``Cslib.LinearAlgebra.BandRow.t) b'))
    return some m!"the step-band certificate is rejected at step {k}, from {row} with bounds \
      {bounds}: {msg}"
  | Cslib.LinearAlgebra.StepBandCert.RowCheck.tail b q =>
    let some msg ← firstFailedCheck (mkAppN (mkConst ``Cslib.LinearAlgebra.StepBandCert.tailChecks)
        #[n, m, p, c, G, o, b, q])
      | return none
    let (row, bounds) ← describeRow k b none
    return some m!"the step-band certificate is rejected at the last row, {row} with bounds \
      {bounds}: {msg}"
  | Cslib.LinearAlgebra.StepBandCert.RowCheck.mismatch =>
    let some nr ← lengthOf 1000000 rows | return none
    let some np ← lengthOf 1000000 pts | return none
    return some m!"the step-band certificate is rejected: the band has {nr} rows and the \
      certificate {np} grid points"
  | _ => return none

/-- The first row of `StepBand.spans` of the band `b` that fails the check `ok` of one row,
described with the interval of `StepBand.spans`. -/
private def firstBadSpan (b : Expr) (ok : Expr → MetaM (Option Bool)) :
    MetaM (Option (MessageData × MessageData)) := do
  let spans := mkApp (mkConst ``Cslib.LinearAlgebra.StepBand.spans)
    (mkApp (mkConst ``Cslib.LinearAlgebra.StepBand.rows) b)
  let some (k, x) ← firstFailing ok spans | return none
  let some (r, next) ← spanOf x | return none
  return some (← describeRow k r next)

/-- Why `band.settles yf ε Ts` is `false`: a negative time, no rows, or the first element of
`StepBand.spans` that fails `StepBand.settlesRow`. -/
private def explainSettles (b yf ε Ts : Expr) : MetaM (Option MessageData) := do
  let claim := m!"the band does not settle within {← describeRat ε} of {← describeRat yf} \
    from t = {← describeRat Ts} on"
  let some (a, _) ← ratOf Ts | return none
  if a < 0 then return some m!"{claim}: the time is negative"
  let some none ← unconsOf (mkApp (mkConst ``Cslib.LinearAlgebra.StepBand.rows) b)
    | let some (row, bounds) ← firstBadSpan b fun x => boolOf
          (mkApp4 (mkConst ``Cslib.LinearAlgebra.StepBand.settlesRow) yf ε Ts x)
        | return none
      return some m!"{claim}: {row} reaches that time, and its bounds {bounds} are not inside \
        [{← describeRat yf} - {← describeRat ε}, {← describeRat yf} + {← describeRat ε}]"
  return some m!"{claim}: the band has no rows"

/-- Why `band.maxLe M` is `false`: the first row that fails `StepBand.maxLeRow`. -/
private def explainMaxLe (b M : Expr) : MetaM (Option MessageData) := do
  let some (row, bounds) ← firstBadSpan b fun x => do
      let_expr Prod.mk _ _ r _ := (← kernelWhnf x) | return none
      boolOf (mkApp2 (mkConst ``Cslib.LinearAlgebra.StepBand.maxLeRow) M r)
    | return none
  return some m!"the band is not bounded above by {← describeRat M}: {row} has the bounds \
    {bounds}"

/-- The conjuncts of a proposition, with metadata removed at every level. -/
private partial def conjuncts (e : Expr) : List Expr :=
  match_expr e.consumeMData with
  | And a b => conjuncts a ++ conjuncts b
  | _ => [e.consumeMData]

/-- Why the false acceptance claim `lhs = true` is false, for the step-band checks. -/
private def explainAcceptance (lhs : Expr) : MetaM (Option MessageData) := do
  let lhs := (← instantiateMVars lhs).consumeMData
  match lhs.getAppFn.constName?, lhs.getAppArgs with
  | some ``Cslib.LinearAlgebra.StepBandCert.check, args => explainCheck args
  | some ``Cslib.LinearAlgebra.StepBand.settles, #[b, yf, ε, Ts] => explainSettles b yf ε Ts
  | some ``Cslib.LinearAlgebra.StepBand.maxLe, #[b, M] => explainMaxLe b M
  | _, _ => return none

/-- The closed claim `P` evaluated by the kernel: `some none` if it is true, `some (some msg)` if
it is false, with why (the failed check for a claim `x = true` about a step-band check, and
otherwise that the kernel evaluates it to `false`), and `none` if it does not reduce. -/
private def explainConjunct (P : Expr) : MetaM (Option (Option MessageData)) := do
  let some ok ← (try boolOf (← mkDecide P) catch _ => pure none) | return none
  if ok then return some none
  if let some (ty, lhs, rhs) := P.consumeMData.eq? then
    if (← whnfR ty).isConstOf ``Bool && (← whnfR rhs).isConstOf ``Bool.true then
      if let some msg ← (try explainAcceptance lhs catch _ => pure none) then
        return some (some msg)
  return some (some m!"the kernel evaluates{indentExpr P}\nto `false`")

end DecideStepBand

open Lean Meta Elab Tactic DecideStepBand KernelExplain

/-- `decide_step_band` proves a closed decidable goal by `decide +kernel`, typically a claim
about a step-response band: `c.check G v o band = true`, `band.settles yf ε Ts = true`,
`band.maxLe M = true`, or a conjunction of such claims. If `decide +kernel` fails, it evaluates
the conjuncts in order with the kernel's weak head normalization and, for the first false one,
reports which check of the step-band checker fails and where (the step or row, its time interval,
and both sides of the failed comparison), in place of `decide`'s message. It keeps `decide`'s
message when a conjunct or check before the failure does not reduce. -/
syntax (name := decideStepBand) "decide_step_band" : tactic

@[tactic decideStepBand, inherit_doc decideStepBand]
def evalDecideStepBand : Tactic := fun _ => do
  let tgt ← instantiateMVars (← getMainTarget)
  withExplanation (evalTactic (← `(tactic| decide +kernel))) do
    for P in conjuncts tgt do
      match ← explainConjunct P with
      | some none => continue
      | some (some msg) => return some m!"decide_step_band: {msg}"
      | none => return none
    return none

end Cslib.Tactic
