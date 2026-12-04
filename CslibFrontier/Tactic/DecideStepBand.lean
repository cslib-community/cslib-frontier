/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.StepBandCertificate
public meta import Lean.Elab.Tactic
public meta import CslibFrontier.Tactic.DecideParse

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
(`Cslib.Tactic.DecideParse.kernelWhnf`, during elaboration, without compiled evaluation). For the
first conjunct that is `false` it reports why:

* an acceptance claim `c.check G v o band = true`: the first failed check before the rows
  (`StepBandCert.headChecks`), or the first rejected step or the last row, with its row, time
  interval and bounds, and the first failed comparison of `StepBandCert.stepComparisons` or
  `StepBandCert.tailComparisons` with both sides;
* `band.settles yf ε Ts = true`: the first row that fails `StepBand.settlesRow`, with its
  interval and bounds;
* `band.maxLe M = true`: the first row that fails `StepBand.maxLeRow`;
* any other false conjunct, including a comparison with `false`: that the kernel evaluates it
  to `false`.

The explanations read the checker's own lists of checks and comparisons, so they cannot drift
from what the checker accepts. If the kernel does not evaluate any conjunct to `false`,
`decide`'s own message is kept.

## Main definitions

* `Cslib.Tactic.decideStepBand`: the tactic `decide_step_band`.
-/

public meta section

namespace Cslib.Tactic.DecideStepBand

open Lean Meta Elab Tactic
open Cslib.Tactic.DecideParse (kernelWhnf)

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

/-- The value of a closed Boolean term, reduced by the kernel. -/
private def boolOf (e : Expr) : MetaM (Option Bool) := do
  let e ← kernelWhnf e
  if e.isConstOf ``Bool.true then return some true
  if e.isConstOf ``Bool.false then return some false
  return none

/-- The elements of a closed list term, reduced by the kernel (at most `fuel` of them). -/
private partial def listOf (fuel : ℕ) (e : Expr) : MetaM (Option (List Expr)) := do
  match_expr ← kernelWhnf e with
  | List.nil _ => return some []
  | List.cons _ x t =>
    if fuel = 0 then return none
    return (← listOf (fuel - 1) t).map (x :: ·)
  | _ => return none

/-- A positive natural number as a float with a binary exponent, so that large numbers do not
overflow. -/
private def natFloat (k : ℕ) : Float × Int :=
  let s := k.log2 - 60
  (Float.ofNat (k >>> s), s)

/-- A rational `a / b` as text: exact when short, and otherwise a decimal approximation that
starts with `≈`. -/
private def showRat (q : Int × ℕ) : String :=
  let (a, b) := q
  let exact := if b = 1 then s!"{a}" else s!"{a}/{b}"
  if exact.length ≤ 24 || a = 0 then exact
  else
    let (x, i) := natFloat a.natAbs
    let (y, j) := natFloat b
    let f := (x / y).scaleB (i - j)
    let e := (Float.log10 f).floor
    let body := if -3 ≤ e && e ≤ 5 then s!"{f}" else s!"{f / Float.pow 10 e}e{e.toInt64}"
    s!"≈ {if a < 0 then "-" else ""}{body}"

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
    | some r' =>
      pure m!"on [{t}, {← describeRat (mkApp (mkConst ``Cslib.LinearAlgebra.BandRow.t) r')}]"
    | none => pure m!"from t = {t} on"
  return (m!"row {k} ({span})",
    m!"[{← field ``Cslib.LinearAlgebra.BandRow.lo}, {← field ``Cslib.LinearAlgebra.BandRow.hi}]")

/-- The names of the sides of `StepBandCert.stepComparisons`, and what each comparison checks. -/
private def stepNames : List (String × String × String) :=
  [("the step must have positive length", "0", "h"),
    ("the radius must not decrease", "0", "r' - r"),
    ("the Taylor remainder and the rounding error must fit the growth of the radius",
      "2 (dᵀ P d + qᵀ P q)", "(r' - r)²"),
    ("the slope bound must be nonnegative", "0", "s"),
    ("the slope bound must cover the slope bound of the decay certificate",
      "γ (B v)ᵀ P (B v)", "s² expLower (2 α t)"),
    ("the row's lower bound must fit the enclosure at the start of the step",
      "lo + s h / 2", "y(t) - g r"),
    ("the row's lower bound must fit the enclosure at the end of the step",
      "lo + s h / 2", "y(t') - g r'"),
    ("the row's upper bound must fit the enclosure at the start of the step",
      "y(t) + g r", "hi - s h / 2"),
    ("the row's upper bound must fit the enclosure at the end of the step",
      "y(t') + g r'", "hi - s h / 2")]

/-- The names of the sides of `StepBandCert.tailComparisons`, and what each comparison checks. -/
private def tailNames : List (String × String × String) :=
  [("the lower bound must be below the final value", "0", "y∞ - lo - g r"),
    ("the upper bound must be above the final value", "0", "hi - y∞ - g r"),
    ("the lower bound must hold from then on", "g² cᵀ P c", "(y∞ - lo - g r)²"),
    ("the upper bound must hold from then on", "g² cᵀ P c", "(hi - y∞ - g r)²")]

/-- How each check of `StepBandCert.headChecks` fails. -/
private def headNames : List String :=
  ["the decay certificate is rejected for the model",
    "the final state is not an equilibrium (A x∞ + B v ≠ 0)",
    "the gain is negative (g < 0)",
    "the gain does not bound the output (γ > g²)",
    "the first row does not have time 0, center -x∞ and a nonnegative radius"]

/-- The first comparison of a list of `StepBandCert.Comparison` terms that does not hold
(`StepBandCert.Comparison.holds`), described with the names of its sides. -/
private def firstFailed (names : List (String × String × String)) (xs : List Expr) :
    MetaM (Option MessageData) := do
  for x in xs, (what, lhs, rhs) in names do
    let some ok ← boolOf (mkApp (mkConst ``Cslib.LinearAlgebra.StepBandCert.Comparison.holds) x)
      | return none
    if !ok then
      let side (f : Name) := mkApp (mkConst f) x
      let strict ← boolOf (side ``Cslib.LinearAlgebra.StepBandCert.Comparison.strict)
      let l ← describeNamed lhs (side ``Cslib.LinearAlgebra.StepBandCert.Comparison.lhs)
      let r ← describeNamed rhs (side ``Cslib.LinearAlgebra.StepBandCert.Comparison.rhs)
      return some m!"{what}, but {l} is not {if strict == some true then "<" else "≤"} {r}"
  return none

/-- Why `c.check G v o band` is `false`, from the arguments of `StepBandCert.check`: the checks of
`StepBandCert.headChecks`, then the steps and the last row in the order of
`StepBandCert.rowsOk`. -/
private def explainCheck (args : Array Expr) : MetaM (Option MessageData) := do
  let #[n, m, p, c, G, v, o, band] := args | return none
  let some heads ← listOf 10 (mkAppN (mkConst ``Cslib.LinearAlgebra.StepBandCert.headChecks)
    #[n, m, p, c, G, v, band]) | return none
  for h in heads, nm in headNames do
    if (← boolOf h) == some false then
      return some m!"the step-band certificate is rejected: {nm}"
  let some rows ← listOf 1000000 (mkApp (mkConst ``Cslib.LinearAlgebra.StepBand.rows) band)
    | return none
  let some pts ← listOf 1000000 (mkApp (mkConst ``Cslib.LinearAlgebra.StepBandCert.points) c)
    | return none
  let mut k := 0
  for b in rows, q in pts do
    match rows[k + 1]?, pts[k + 1]? with
    | some b', some q' =>
      let ok := mkAppN (mkConst ``Cslib.LinearAlgebra.StepBandCert.stepOk)
        #[n, m, p, c, G, v, o, b, b', q, q']
      if (← boolOf ok) == some false then
        let some cmps ← listOf 20 (mkAppN
          (mkConst ``Cslib.LinearAlgebra.StepBandCert.stepComparisons)
          #[n, m, p, c, G, v, o, b, b', q, q']) | return none
        let some msg ← firstFailed stepNames cmps | return none
        let (row, bounds) ← describeRow k b (some b')
        return some m!"the step-band certificate is rejected at step {k}, from {row} with \
          bounds {bounds}: {msg}"
    | none, none =>
      let ok := mkAppN (mkConst ``Cslib.LinearAlgebra.StepBandCert.tailOk)
        #[n, m, p, c, G, o, b, q]
      if (← boolOf ok) == some false then
        let some cmps ← listOf 20 (mkAppN
          (mkConst ``Cslib.LinearAlgebra.StepBandCert.tailComparisons)
          #[n, m, p, c, G, o, b, q]) | return none
        let some msg ← firstFailed tailNames cmps | return none
        let (row, bounds) ← describeRow k b none
        return some m!"the step-band certificate is rejected at the last row, {row} with \
          bounds {bounds}: {msg}"
      return none
    | _, _ => break
    k := k + 1
  return some m!"the step-band certificate is rejected: the band has {rows.length} rows and the \
    certificate {pts.length} grid points"

/-- The first row of the band `b`, with the time at which its interval ends, that fails the
check `ok` of one row, described. -/
private def firstBadRow (b : Expr) (ok : Expr → Option Expr → MetaM (Option Bool)) :
    MetaM (Option (MessageData × MessageData)) := do
  let some rows ← listOf 1000000 (mkApp (mkConst ``Cslib.LinearAlgebra.StepBand.rows) b)
    | return none
  let mut k := 0
  for r in rows do
    let next := rows[k + 1]?
    if (← ok r next) == some false then return some (← describeRow k r next)
    k := k + 1
  return none

/-- The pair `(r, end)` of a row and the time at which its interval ends, as in
`StepBand.spans`. -/
private def spanExpr (r : Expr) (next : Option Expr) : Expr :=
  let opt := mkApp (mkConst ``Option [0]) (mkConst ``Rat)
  let e := match next with
    | some r' => mkApp2 (mkConst ``Option.some [0]) (mkConst ``Rat)
        (mkApp (mkConst ``Cslib.LinearAlgebra.BandRow.t) r')
    | none => mkApp (mkConst ``Option.none [0]) (mkConst ``Rat)
  mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Cslib.LinearAlgebra.BandRow) opt r e

/-- Why `band.settles yf ε Ts` is `false`: the first row that fails `StepBand.settlesRow`. -/
private def explainSettles (b yf ε Ts : Expr) : MetaM (Option MessageData) := do
  let claim := m!"the band does not settle within {← describeRat ε} of {← describeRat yf} \
    from t = {← describeRat Ts} on"
  if let some (a, _) ← ratOf Ts then
    if a < 0 then return some m!"{claim}: the time is negative"
  let some rows ← listOf 1000000 (mkApp (mkConst ``Cslib.LinearAlgebra.StepBand.rows) b)
    | return none
  if rows.isEmpty then return some m!"{claim}: the band has no rows"
  let some (row, bounds) ← firstBadRow b fun r next => boolOf
      (mkApp4 (mkConst ``Cslib.LinearAlgebra.StepBand.settlesRow) yf ε Ts (spanExpr r next))
    | return none
  return some m!"{claim}: {row} reaches that time, and its bounds {bounds} are not inside \
    [{← describeRat yf} - {← describeRat ε}, {← describeRat yf} + {← describeRat ε}]"

/-- Why `band.maxLe M` is `false`: the first row that fails `StepBand.maxLeRow`. -/
private def explainMaxLe (b M : Expr) : MetaM (Option MessageData) := do
  let some (row, bounds) ← firstBadRow b fun r _ =>
      boolOf (mkApp2 (mkConst ``Cslib.LinearAlgebra.StepBand.maxLeRow) M r)
    | return none
  return some m!"the band is not bounded above by {← describeRat M}: {row} has the bounds \
    {bounds}"

/-- The conjuncts of a proposition. -/
private partial def conjuncts (e : Expr) : List Expr :=
  match_expr e with
  | And a b => conjuncts a ++ conjuncts b
  | _ => [e]

/-- Why the failed acceptance claim `lhs = true` is false, for the step-band checks. -/
private def explainAcceptance (lhs : Expr) : MetaM (Option MessageData) := do
  let lhs ← instantiateMVars lhs
  match lhs.getAppFn.constName?, lhs.getAppArgs with
  | some ``Cslib.LinearAlgebra.StepBandCert.check, args => explainCheck args
  | some ``Cslib.LinearAlgebra.StepBand.settles, #[b, yf, ε, Ts] => explainSettles b yf ε Ts
  | some ``Cslib.LinearAlgebra.StepBand.maxLe, #[b, M] => explainMaxLe b M
  | _, _ => return none

/-- Why the closed claim `P` is false: a claim `x = true` about a step-band check is explained by
the check that fails, found by the kernel; any other claim that the kernel evaluates to `false` is
reported as such; `none` otherwise. -/
private def explainConjunct (P : Expr) : MetaM (Option MessageData) := do
  if let some (ty, lhs, rhs) := P.consumeMData.eq? then
    if (← whnfR ty).isConstOf ``Bool && (← whnfR rhs).isConstOf ``Bool.true then
      if let some msg ← explainAcceptance lhs then return some msg
  let some false ← (try boolOf (← mkDecide P) catch _ => pure none) | return none
  return some m!"the kernel evaluates{indentExpr P}\nto `false`"

end DecideStepBand

open Lean Meta Elab Tactic DecideStepBand

/-- `decide_step_band` proves a closed decidable goal by `decide +kernel`, typically a claim
about a step-response band: `c.check G v o band = true`, `band.settles yf ε Ts = true`,
`band.maxLe M = true`, or a conjunction of such claims. If `decide +kernel` fails, it evaluates
each conjunct with the kernel's weak head normalization and, for the first false one, reports
which check of the step-band checker fails and where (the step or row, its time interval, and
both sides of the failed comparison), in place of `decide`'s message. -/
syntax (name := decideStepBand) "decide_step_band" : tactic

@[tactic decideStepBand, inherit_doc decideStepBand]
def evalDecideStepBand : Tactic := fun _ => do
  let tgt ← instantiateMVars (← getMainTarget)
  try
    evalTactic (← `(tactic| decide +kernel))
  catch ex =>
    let .error ref _ := ex | throw ex
    for P in conjuncts tgt.consumeMData do
      if let some msg ← (try explainConjunct P catch _ => pure none) then
        throw (.error ref m!"decide_step_band: {msg}")
    throw ex

end Cslib.Tactic
