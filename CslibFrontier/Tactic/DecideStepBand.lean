/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.StepBandCertificate
public meta import Lean.Elab.Tactic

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
evaluate, with the kernel's weak head normalization (`Lean.Kernel.whnf`, during elaboration,
without compiled evaluation), each conjunct of the goal, and for the first one that is `false` it
reports which check failed and where:

* for `c.check G v o band = true`: the failed part of the certificate (the decay certificate, the
  final state, the gain `g`, the first row), or the first rejected step, with its rows, its time
  interval and the two sides of the failed inequality, or the last row;
* for `band.settles yf ε Ts = true`: the first row whose interval reaches `Ts` and leaves
  `[yf - ε, yf + ε]`, with its interval and bounds;
* for `band.maxLe M = true`: the first row whose upper bound exceeds `M`.

A false conjunct of another form is reported as evaluated to `false`. If the kernel cannot
evaluate any conjunct to `false`, `decide`'s own message is kept.

The diagnostic functions below locate the failure: they compute the same quantities as the
checker, but nothing is proved with them.

## Main definitions

* `Cslib.Tactic.decideStepBand`: the tactic `decide_step_band`.
* `Cslib.LinearAlgebra.StepBandCert.checkStages`, `StepBandCert.rowsFailure`,
  `StepBandCert.stepChecksAt`, `StepBandCert.tailChecksAt`, `StepBand.settlesFailure`,
  `StepBand.maxLeFailure`, `StepBand.spanAt`: the diagnostics it evaluates.
-/

public section

namespace Cslib.LinearAlgebra

namespace StepBand

/-- Diagnostics for `decide_step_band`: the index in `StepBand.spans` of the first row that
makes `StepBand.settles` fail, and the number of rows if there is none. -/
@[expose] def settlesFailure (b : StepBand) (yf ε Ts : ℚ) : ℕ :=
  (spans b.rows).findIdx fun p =>
    !(p.2.any (· < Ts) || (decide (yf - ε ≤ p.1.lo) && decide (p.1.hi ≤ yf + ε)))

/-- Diagnostics for `decide_step_band`: the index of the first row whose upper bound exceeds `M`,
and the number of rows if there is none. -/
@[expose] def maxLeFailure (b : StepBand) (M : ℚ) : ℕ :=
  b.rows.findIdx fun r => !decide (r.hi ≤ M)

/-- Diagnostics for `decide_step_band`: row `k` of the band with the time at which its interval
ends (`StepBand.spans`). -/
@[expose] def spanAt (b : StepBand) (k : ℕ) : BandRow × Option ℚ :=
  (spans b.rows).getD k (⟨0, 0, 0⟩, none)

end StepBand

namespace StepBandCert

variable {n m p : ℕ} (c : StepBandCert) (G : RatLTI n m p) (v : List ℚ) (o : Fin p)

/-- Diagnostics for `decide_step_band`: the checks of `StepBandCert.check` before the rows, in
order: the decay certificate, the final state, `0 ≤ g`, `γ ≤ g²` and the first row. -/
@[expose] def checkStages (band : StepBand) : List Bool :=
  [c.decay.check G, sumIsZero n (rowsMulVec n n G.A c.xinf) (rowsMulVec n m G.B v),
    decide (0 ≤ c.g), decide (c.decay.γ ≤ c.g ^ 2), c.headOk n band.rows c.points]

/-- Diagnostics for `decide_step_band`: the index of the first step of `StepBandCert.rowsOk`
that fails, counting from `0`; the index of the last row if every step passes. -/
@[expose] def rowsFailure : List BandRow → List GridPoint → ℕ
  | b :: b' :: bs, q :: q' :: qs =>
    if c.stepOk G v o b b' q q' then rowsFailure (b' :: bs) (q' :: qs) + 1 else 0
  | _, _ => 0

/-- Diagnostics for `decide_step_band`: the comparisons of `StepBandCert.stepOk` for step `k`
of the band, in order, each as its verdict and its two sides. Empty if there is no step `k`. -/
@[expose] def stepChecksAt (band : StepBand) (k : ℕ) : List (Bool × ℚ × ℚ) :=
  match band.rows.drop k, c.points.drop k with
  | b :: b' :: _, q :: q' :: _ =>
    let h := b'.t - b.t
    let tay := taylor n G.A h c.order q.c
    let d := vecLin n 1 (-1) tay.1 q'.c
    let δ := q'.r - q.r
    let y₁ := c.yinf G o + outDev G o q.c
    let y₂ := c.yinf G o + outDev G o q'.c
    let w := q.s * h / 2
    let e := 2 * (quadForm n c.decay.P d + quadForm n c.decay.P tay.2)
    let sl := q.s ^ 2 * expLower c.expTerms (2 * c.decay.α * b.t)
    [(decide (0 < h), 0, h), (decide (0 ≤ δ), 0, δ), (decide (e ≤ δ ^ 2), e, δ ^ 2),
      (decide (0 ≤ q.s), 0, q.s), (decide (c.slopeEnergy G v ≤ sl), c.slopeEnergy G v, sl),
      (decide (b.lo + w ≤ y₁ - c.g * q.r), b.lo + w, y₁ - c.g * q.r),
      (decide (b.lo + w ≤ y₂ - c.g * q'.r), b.lo + w, y₂ - c.g * q'.r),
      (decide (y₁ + c.g * q.r ≤ b.hi - w), y₁ + c.g * q.r, b.hi - w),
      (decide (y₂ + c.g * q'.r ≤ b.hi - w), y₂ + c.g * q'.r, b.hi - w)]
  | _, _ => []

/-- Diagnostics for `decide_step_band`: the comparisons of `StepBandCert.tailOk` for the last
row `k` of the band, in order, each as its verdict and its two sides. -/
@[expose] def tailChecksAt (band : StepBand) (k : ℕ) : List (Bool × ℚ × ℚ) :=
  match band.rows.drop k, c.points.drop k with
  | [b], [q] =>
    let e₁ := c.yinf G o - b.lo - c.g * q.r
    let e₂ := b.hi - c.yinf G o - c.g * q.r
    let Q := c.g ^ 2 * quadForm n c.decay.P q.c
    [(decide (0 ≤ e₁), 0, e₁), (decide (0 ≤ e₂), 0, e₂), (decide (Q ≤ e₁ ^ 2), Q, e₁ ^ 2),
      (decide (Q ≤ e₂ ^ 2), Q, e₂ ^ 2)]
  | _, _ => []

end StepBandCert

end Cslib.LinearAlgebra

end

public meta section

namespace Cslib.Tactic.DecideStepBand

open Lean Meta Elab Tactic

/-- The kernel's weak head normal form of `e`. Diagnostics only: nothing is proved with it. -/
private def kernelWhnf (e : Expr) : MetaM Expr := do
  ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)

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

/-- A positive natural number as a float, with a binary exponent so that large numbers do not
overflow. -/
private def natFloat (k : ℕ) : Float × Int :=
  let s := k.log2 - 60
  (Float.ofNat (k >>> s), s)

/-- A rational `a / b`, written exactly when it is short and as a decimal approximation
otherwise. -/
private def showRat (q : Int × ℕ) : String :=
  let (a, b) := q
  let exact := if b = 1 then s!"{a}" else s!"{a}/{b}"
  if exact.length ≤ 24 then exact
  else if a = 0 then "0"
  else
    let (x, i) := natFloat a.natAbs
    let (y, j) := natFloat b
    let f := (x / y).scaleB (i - j)
    s!"≈ {if a < 0 then "-" else ""}{f}"

/-- A closed rational term as text, or the term itself if the kernel does not reduce it. -/
private def describeRat (e : Expr) : MetaM MessageData := do
  return match ← ratOf e with
    | some q => m!"{showRat q}"
    | none => m!"{e}"

/-- The parts of a `BandRow` term: its time, lower and upper bounds. -/
private def rowParts (r : Expr) : MetaM (MessageData × MessageData × MessageData) := do
  return (← describeRat (mkApp (mkConst ``Cslib.LinearAlgebra.BandRow.t) r),
    ← describeRat (mkApp (mkConst ``Cslib.LinearAlgebra.BandRow.lo) r),
    ← describeRat (mkApp (mkConst ``Cslib.LinearAlgebra.BandRow.hi) r))

/-- Row `k` of the band `b` as text: its index and interval, and its bounds `[lo, hi]`. -/
private def describeSpan (b : Expr) (k : ℕ) : MetaM (MessageData × MessageData) := do
  let sp := mkApp2 (mkConst ``Cslib.LinearAlgebra.StepBand.spanAt) b (mkNatLit k)
  let opt := mkApp (mkConst ``Option [0]) (mkConst ``Rat)
  let r := mkApp3 (mkConst ``Prod.fst [0, 0]) (mkConst ``Cslib.LinearAlgebra.BandRow) opt sp
  let e := mkApp3 (mkConst ``Prod.snd [0, 0]) (mkConst ``Cslib.LinearAlgebra.BandRow) opt sp
  let (t, lo, hi) ← rowParts r
  let upto ← match_expr ← kernelWhnf e with
    | Option.some _ u => pure m!"on [{t}, {← describeRat u}]"
    | _ => pure m!"from t = {t} on"
  return (m!"row {k} ({upto})", m!"[{lo}, {hi}]")

/-- A comparison of the checker: what it checks, the names of its two sides, and whether it is
strict. -/
private structure Comparison where
  /-- What the comparison checks. -/
  what : String
  /-- The left side. -/
  lhs : String
  /-- The right side. -/
  rhs : String
  /-- Whether the comparison is `<` rather than `≤`. -/
  strict : Bool := false

/-- The comparisons of `StepBandCert.stepChecksAt`. -/
private def stepNames : List Comparison :=
  [⟨"the step must have positive length", "0", "h", true⟩,
    ⟨"the radius must not decrease", "0", "r' - r", false⟩,
    ⟨"the Taylor remainder and the rounding error must fit the growth of the radius",
      "2 (dᵀ P d + qᵀ P q)", "(r' - r)²", false⟩,
    ⟨"the slope bound must be nonnegative", "0", "s", false⟩,
    ⟨"the slope bound must cover the slope bound of the decay certificate",
      "γ (B v)ᵀ P (B v)", "s² expLower (2 α t)", false⟩,
    ⟨"the row's lower bound must fit the enclosure at the start of the step",
      "lo + s h / 2", "y(t) - g r", false⟩,
    ⟨"the row's lower bound must fit the enclosure at the end of the step",
      "lo + s h / 2", "y(t') - g r'", false⟩,
    ⟨"the row's upper bound must fit the enclosure at the start of the step",
      "y(t) + g r", "hi - s h / 2", false⟩,
    ⟨"the row's upper bound must fit the enclosure at the end of the step",
      "y(t') + g r'", "hi - s h / 2", false⟩]

/-- The comparisons of `StepBandCert.tailChecksAt`. -/
private def tailNames : List Comparison :=
  [⟨"the lower bound must be below the final value", "0", "y∞ - lo - g r", false⟩,
    ⟨"the upper bound must be above the final value", "0", "hi - y∞ - g r", false⟩,
    ⟨"the lower bound must hold from then on", "g² cᵀ P c", "(y∞ - lo - g r)²", false⟩,
    ⟨"the upper bound must hold from then on", "g² cᵀ P c", "(hi - y∞ - g r)²", false⟩]

/-- How the checks of `StepBandCert.checkStages` fail. -/
private def stageNames : List String :=
  ["the decay certificate is rejected for the model",
    "the final state is not an equilibrium (A x∞ + B v ≠ 0)",
    "the gain is negative (g < 0)",
    "the gain does not bound the output (γ > g²)",
    "the first row does not have time 0, center -x∞ and a nonnegative radius"]

/-- The first failed comparison in a list of `(verdict, lhs, rhs)` terms, described. -/
private def firstFailed (names : List Comparison) (xs : List Expr) :
    MetaM (Option MessageData) := do
  let qq := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Rat) (mkConst ``Rat)
  for x in xs, nm in names do
    let some ok ← boolOf (mkApp3 (mkConst ``Prod.fst [0, 0]) (mkConst ``Bool) qq x)
      | return none
    if !ok then
      let pr := mkApp3 (mkConst ``Prod.snd [0, 0]) (mkConst ``Bool) qq x
      let side (name : String) (e : Expr) : MetaM MessageData := do
        if name == "0" then return m!"0"
        match ← ratOf e with
        | some q =>
          let v := showRat q
          return if v.startsWith "≈" then m!"{name} {v}" else m!"{name} = {v}"
        | none => return m!"{name} = {e}"
      let l ← side nm.lhs (mkApp3 (mkConst ``Prod.fst [0, 0]) (mkConst ``Rat) (mkConst ``Rat) pr)
      let r ← side nm.rhs (mkApp3 (mkConst ``Prod.snd [0, 0]) (mkConst ``Rat) (mkConst ``Rat) pr)
      let rel := if nm.strict then "<" else "≤"
      return some m!"{nm.what}, but {l} is not {rel} {r}"
  return none

/-- Why `c.check G v o band` is `false`, from the arguments of `StepBandCert.check`. -/
private def explainCheck (args : Array Expr) : MetaM (Option MessageData) := do
  let #[n, m, p, c, G, v, o, band] := args | return none
  let stages ← listOf 10 (mkAppN (mkConst ``Cslib.LinearAlgebra.StepBandCert.checkStages)
    #[n, m, p, c, G, v, band])
  let some stages := stages | return none
  for s in stages, nm in stageNames do
    if (← boolOf s) == some false then
      return some m!"the step-band certificate is rejected: {nm}"
  let rows := mkApp (mkConst ``Cslib.LinearAlgebra.StepBand.rows) band
  let pts := mkApp (mkConst ``Cslib.LinearAlgebra.StepBandCert.points) c
  let some k ← natOf (mkAppN (mkConst ``Cslib.LinearAlgebra.StepBandCert.rowsFailure)
    #[n, m, p, c, G, v, o, rows, pts]) | return none
  let steps ← listOf 20 (mkAppN (mkConst ``Cslib.LinearAlgebra.StepBandCert.stepChecksAt)
    #[n, m, p, c, G, v, o, band, mkNatLit k])
  if let some steps := steps then
    if let some msg ← firstFailed stepNames steps then
      let (row, bounds) ← describeSpan band k
      return some m!"the step-band certificate is rejected at step {k}, from {row} with \
        bounds {bounds}: {msg}"
  let tail ← listOf 20 (mkAppN (mkConst ``Cslib.LinearAlgebra.StepBandCert.tailChecksAt)
    #[n, m, p, c, G, o, band, mkNatLit k])
  if let some tail := tail then
    if let some msg ← firstFailed tailNames tail then
      let (row, bounds) ← describeSpan band k
      return some m!"the step-band certificate is rejected at the last row, {row} with \
        bounds {bounds}: {msg}"
    if tail.isEmpty then
      return some m!"the step-band certificate is rejected: the band's rows and the \
        certificate's grid points do not match (from row {k} on)"
  return none

/-- Why `band.settles yf ε Ts` is `false`. -/
private def explainSettles (b yf ε Ts : Expr) : MetaM (Option MessageData) := do
  let claim := m!"the band does not settle within {← describeRat ε} of {← describeRat yf} \
    from t = {← describeRat Ts} on"
  if let some (a, _) ← ratOf Ts then
    if a < 0 then return some m!"{claim}: the time is negative"
  let some k ← natOf (mkApp4 (mkConst ``Cslib.LinearAlgebra.StepBand.settlesFailure) b yf ε Ts)
    | return none
  let some rows ← listOf 100000 (mkApp (mkConst ``Cslib.LinearAlgebra.StepBand.rows) b)
    | return none
  if rows.isEmpty then return some m!"{claim}: the band has no rows"
  if k ≥ rows.length then return none
  let (row, bounds) ← describeSpan b k
  return some m!"{claim}: {row} reaches that time, and its bounds {bounds} are not inside \
    [{← describeRat yf} - {← describeRat ε}, {← describeRat yf} + {← describeRat ε}]"

/-- Why `band.maxLe M` is `false`. -/
private def explainMaxLe (b M : Expr) : MetaM (Option MessageData) := do
  let some k ← natOf (mkApp2 (mkConst ``Cslib.LinearAlgebra.StepBand.maxLeFailure) b M)
    | return none
  let (row, bounds) ← describeSpan b k
  return some m!"the band is not bounded above by {← describeRat M}: {row} has the bounds \
    {bounds}"

/-- The conjuncts of a proposition. -/
private partial def conjuncts (e : Expr) : List Expr :=
  match_expr e with
  | And a b => conjuncts a ++ conjuncts b
  | _ => [e]

/-- Why the closed claim `P` is false: `none` if the kernel does not evaluate it to `false`. -/
private def explainConjunct (P : Expr) : MetaM (Option MessageData) := do
  let some false ← (try boolOf (← mkDecide P) catch _ => pure none) | return none
  let reason ← match P.consumeMData.eq? with
    | some (_, lhs, _) =>
      let lhs ← instantiateMVars lhs
      match lhs.getAppFn.constName?, lhs.getAppArgs with
      | some ``Cslib.LinearAlgebra.StepBandCert.check, args => explainCheck args
      | some ``Cslib.LinearAlgebra.StepBand.settles, #[b, yf, ε, Ts] => explainSettles b yf ε Ts
      | some ``Cslib.LinearAlgebra.StepBand.maxLe, #[b, M] => explainMaxLe b M
      | _, _ => pure none
    | none => pure none
  return some (reason.getD m!"the kernel evaluates{indentExpr P}\nto `false`")

end DecideStepBand

open Lean Meta Elab Tactic DecideStepBand

/-- `decide_step_band` proves a closed decidable goal by `decide +kernel`, typically a claim
about a step-response band: `c.check G v o band = true`, `band.settles yf ε Ts = true`,
`band.maxLe M = true`, or a conjunction of such claims. If `decide +kernel` fails, it evaluates
each conjunct with the kernel's weak head normalization and, for the first false one, reports
which check failed and where (the step or row, its time interval, and both sides of the failed
inequality), in place of `decide`'s message. -/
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
