/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (standalone zero-TCB explicit-state checker)

public import CslibFrontierCheck.Exec
public import CslibFrontierCheck.Liveness
public import Std.Data.HashMap

/-!
# Exact `Std.HashMap` BFS, diff-trace printer, and ablation runner

Unaudited, zero-TCB explicit-state discovery library (strictly outside `CslibFrontier`).
Uses exact `Std.HashMap σ Nat` state deduplication (no lossy hash-only fingerprinting) and
single-threaded FIFO exploration so every reported invariant, action-property, or deadlock
counterexample has minimum transition length.

Imports only `Init`, `Std.Data.HashMap`, `CslibFrontierCheck.Exec`, and
`CslibFrontierCheck.Liveness`, so native executables do not link `Mathlib`, `Cslib`, or
`Lean` compiler libraries.

## Main definitions

* `CslibFrontierCheck.CheckConfig`: invariants, action properties, liveness properties,
  state/depth budgets, deadlock/quiescence options, and initial hash-table capacity.
* `CslibFrontierCheck.CheckStats`: generated/distinct/queued counts, depth, monotonic
  nanosecond timings, and SCC counters.
* `CslibFrontierCheck.CheckVerdict`, `CslibFrontierCheck.CheckResult`: outcome and stats.
* `CslibFrontierCheck.refinesActionProp`, `CslibFrontierCheck.refinesExecSpec`:
  stuttering-refinement action-property builders.
* `CslibFrontierCheck.checkSpec`: run exact bounded BFS and optional `P ~> Q` liveness.
* `CslibFrontierCheck.formatTrace`, `CslibFrontierCheck.formatSummary`,
  `CslibFrontierCheck.formatResult`, `CslibFrontierCheck.runAblation`: reporting helpers.
-/

public section

namespace CslibFrontierCheck

/-- Configuration for a single `checkSpec` run. -/
structure CheckConfig (σ Act : Type) where
  /-- Named state invariants checked on every discovered reachable state. -/
  invariants : Array (String × (σ → Bool)) := #[]
  /-- Named transition invariants checked on every explored edge `(s, a, s')`. -/
  actionProps : Array (String × (σ → Act → σ → Bool)) := #[]
  /-- Named `P ~> Q` liveness properties checked after exhaustive BFS completes. -/
  liveness : Array (ExecLeadsTo σ) := #[]
  /-- Maximum number of distinct reachable states before returning `.budgetExceeded`. -/
  maxStates : Nat := 2_000_000
  /-- Optional 1-indexed maximum BFS depth (initial states are depth 1). Rejected when
  combined with `liveness` because truncated edges would create spurious stuttering. -/
  maxDepth : Option Nat := none
  /-- Whether a state with no outgoing actions and `!isQuiescent s` is a deadlock. -/
  checkDeadlock : Bool := true
  /-- Predicate marking legitimate terminal states exempt from deadlock reporting. -/
  isQuiescent : σ → Bool := fun _ => false
  /-- Independently verify every extracted liveness lasso against `E.actions`. -/
  verifyLassos : Bool := true
  /-- Initial `Std.HashMap` capacity. -/
  initCapacity : Nat := 1024

/-- Performance and graph-size statistics for a `checkSpec` run. -/
structure CheckStats where
  /-- Total states generated (initial states plus every explored outgoing edge). -/
  generated : Nat := 0
  /-- Distinct reachable states inserted into the exact seen map. -/
  distinct : Nat := 0
  /-- States still queued when the run stopped (`0` on exhaustive completion). -/
  queued : Nat := 0
  /-- 1-indexed maximum BFS depth reached (initial states have depth `1`). -/
  maxDepth : Nat := 0
  /-- Monotonic elapsed nanoseconds in the BFS phase. -/
  bfsNs : Nat := 0
  /-- Monotonic elapsed nanoseconds in the liveness phase (`0` when skipped). -/
  livenessNs : Nat := 0
  /-- Total monotonic elapsed nanoseconds. -/
  totalNs : Nat := 0
  /-- Whether the liveness phase ran. -/
  checkedLiveness : Bool := false
  /-- Total SCCs inspected across all liveness properties. -/
  sccsChecked : Nat := 0
  /-- Total Tarjan/Streett sub-SCC rounds across all liveness properties. -/
  subSccRounds : Nat := 0
  deriving Inhabited, Repr

/-- Outcome of `checkSpec`. -/
inductive CheckVerdict (σ Act : Type) where
  /-- Every checked property held over the explored state space. -/
  | ok
  /-- A state invariant `name` failed at the end of `trace`. -/
  | invariantViolation (name : String) (trace : Array (Option Act × σ))
  /-- An action property `name` failed on the final edge of `trace`. -/
  | actionViolation (name : String) (trace : Array (Option Act × σ))
  /-- A non-quiescent state with no outgoing transitions was reached at the end of `trace`. -/
  | deadlock (trace : Array (Option Act × σ))
  /-- A `P ~> Q` liveness property `name` was violated by a fair lasso (or stutter). -/
  | livenessLasso (name : String) (trace : Array (Option Act × σ))
      (triggerIdx : Nat) (loopStart : Nat) (isStutter : Bool) (verified : Bool)
  /-- Exploration stopped after exceeding `CheckConfig.maxStates`. -/
  | budgetExceeded
  /-- The configuration combined incompatible options (for example `canon?` with liveness). -/
  | configError (msg : String)

/-- Full result of `checkSpec`. -/
structure CheckResult (σ Act : Type) where
  /-- Verdict of the run. -/
  verdict : CheckVerdict σ Act
  /-- Counters and monotonic timings. -/
  stats : CheckStats

/-- Build a stuttering-refinement action property `f s' == f s || absNext (f s) (f s')`. -/
def refinesActionProp {σ Act σA : Type} [BEq σA]
    (name : String) (f : σ → σA) (absNext : σA → σA → Bool) :
    String × (σ → Act → σ → Bool) :=
  (name, fun s _ s' =>
    let a := f s
    let a' := f s'
    a' == a || absNext a a')

/-- Build a stuttering-refinement action property from an abstract `ExecSpec`. -/
def refinesExecSpec {σ Act σA ActA : Type} [BEq σA]
    (name : String) (abs : ExecSpec σA ActA) (f : σ → σA) :
    String × (σ → Act → σ → Bool) :=
  refinesActionProp name f fun a a' => (abs.actions a).any fun (_, t) => t == a'

private def reconstructTrace {σ Act : Type}
    (states : Array σ) (parent : Array Nat) (parentAct : Array (Option Act))
    (idx : Nat) : Array (Option Act × σ) := Id.run do
  let mut rev : Array (Option Act × σ) := #[]
  let mut cur := idx
  let mut guard := states.size + 1
  while guard > 0 do
    guard := guard - 1
    if h : cur < states.size then
      rev := rev.push (parentAct[cur]!, states[cur])
      let p := parent[cur]!
      if p == cur then break
      cur := p
    else
      break
  return rev.reverse

private def pickAction {σ Act : Type} [BEq σ] (E : ExecSpec σ Act)
    (s s' : σ) (reqMask? : Option (Nat × Nat)) : Option Act := Id.run do
  let acts := E.actions s
  if let some (rw, rs) := reqMask? then
    for (a, t) in acts do
      if t == s' then
        let (w, sf) := actionFairMasks E a
        if (w &&& rw) == rw && (sf &&& rs) == rs then
          return some a
  for (a, t) in acts do
    if t == s' then
      return some a
  return none

private def materializeLasso {σ Act : Type} [BEq σ] (E : ExecSpec σ Act)
    (states : Array σ) (raw : RawLasso) : Array (Option Act × σ) := Id.run do
  let mut tr : Array (Option Act × σ) := Array.mkEmpty raw.nodes.size
  for i in *...raw.nodes.size do
    let nid := raw.nodes[i]!
    if hN : nid < states.size then
      let st := states[nid]
      if i == 0 then
        tr := tr.push (none, st)
      else
        let act? := match tr[i - 1]? with
          | some (_, prevSt) =>
            let req? :=
              if !raw.isStutter && i > raw.loopStart then
                raw.reqEdgeMasks[i - raw.loopStart - 1]?
              else none
            pickAction E prevSt st req?
          | none => none
        tr := tr.push (act?, st)
  return tr

private def checkInvs {σ : Type} (invs : Array (String × (σ → Bool))) (s : σ) :
    Option String := Id.run do
  for (name, p) in invs do
    if !p s then return some name
  return none

private def checkActs {σ Act : Type} (props : Array (String × (σ → Act → σ → Bool)))
    (s : σ) (a : Act) (s' : σ) : Option String := Id.run do
  for (name, p) in props do
    if !p s a s' then return some name
  return none

private def validateConfig {σ Act : Type} (E : ExecSpec σ Act)
    (cfg : CheckConfig σ Act) : Option String :=
  if E.canon?.isSome && (!cfg.liveness.isEmpty || !cfg.actionProps.isEmpty) then
    some "symmetry canonicalizer (`canon?`) cannot be combined with liveness or action properties"
  else if cfg.maxDepth.isSome && !cfg.liveness.isEmpty then
    some "`maxDepth` cannot be combined with liveness (truncated edges cause spurious stuttering)"
  else
    none

private def runLivenessPhase {σ Act : Type} [BEq σ] (E : ExecSpec σ Act)
    (cfg : CheckConfig σ Act) (G : FairGraph) (states : Array σ) (parent : Array Nat)
    (generated maxD t0 tBfs : Nat) : IO (CheckResult σ Act) := do
  let bfsNs := tBfs - t0
  let mut totalSccs := 0
  let mut totalRounds := 0
  for prop in cfg.liveness do
    let (lasso?, ls) := checkLeadsTo G states parent prop
    totalSccs := totalSccs + ls.sccsChecked
    totalRounds := totalRounds + ls.subSccRounds
    if let some raw := lasso? then
      let tr := materializeLasso E states raw
      let ok := if cfg.verifyLassos then
          verifyLasso E prop tr raw.triggerIdx raw.loopStart raw.isStutter
        else true
      let tEnd ← IO.monoNanosNow
      return {
        verdict := .livenessLasso prop.name tr raw.triggerIdx raw.loopStart raw.isStutter ok
        stats := { generated, distinct := states.size, queued := 0, maxDepth := maxD,
                   bfsNs, livenessNs := tEnd - tBfs, totalNs := tEnd - t0,
                   checkedLiveness := true, sccsChecked := totalSccs,
                   subSccRounds := totalRounds }
      }
  let tEnd ← IO.monoNanosNow
  return {
    verdict := .ok
    stats := { generated, distinct := states.size, queued := 0, maxDepth := maxD,
               bfsNs, livenessNs := tEnd - tBfs, totalNs := tEnd - t0,
               checkedLiveness := true, sccsChecked := totalSccs,
               subSccRounds := totalRounds }
  }

/-- Run exact `Std.HashMap` bounded BFS and optional `P ~> Q` iterative Tarjan / Streett
SCC liveness checking, recording monotonic timings. -/
def checkSpec {σ Act : Type} [BEq σ] [Hashable σ]
    (E : ExecSpec σ Act) (cfg : CheckConfig σ Act := {}) : IO (CheckResult σ Act) := do
  let t0 ← IO.monoNanosNow
  if let some msg := validateConfig E cfg then
    let t1 ← IO.monoNanosNow
    return { verdict := .configError msg, stats := { totalNs := t1 - t0 } }
  let needGraph := !cfg.liveness.isEmpty
  let hasInvs := !cfg.invariants.isEmpty
  let hasActs := !cfg.actionProps.isEmpty
  let preCap := min cfg.initCapacity 65536
  let mut seen : Std.HashMap σ Nat := Std.HashMap.emptyWithCapacity cfg.initCapacity
  let mut states : Array σ := Array.mkEmpty preCap
  let mut parent : Array Nat := Array.mkEmpty preCap
  let mut parentAct : Array (Option Act) := Array.mkEmpty preCap
  let mut depths : Array Nat := Array.mkEmpty preCap
  let mut adj : Array (Array FairEdge) := #[]
  let mut enWf : Array Nat := #[]
  let mut enSf : Array Nat := #[]
  let mut generated : Nat := 0
  let mut maxD : Nat := 0
  -- Seed initial states (depth 1).
  for sRaw in E.inits do
    generated := generated + 1
    let s := match E.canon? with | some c => c sRaw | none => sRaw
    let id := states.size
    let (prev?, seen') := seen.getThenInsertIfNew? s id
    seen := seen'
    if prev?.isNone then
      states := states.push s
      parent := parent.push id
      parentAct := parentAct.push none
      depths := depths.push 1
      if maxD < 1 then maxD := 1
      if hasInvs then
        if let some badName := checkInvs cfg.invariants s then
          let t1 ← IO.monoNanosNow
          return {
            verdict := .invariantViolation badName #[(none, s)]
            stats := { generated, distinct := states.size, queued := states.size,
                       maxDepth := maxD, bfsNs := t1 - t0, totalNs := t1 - t0 }
          }
      if states.size > cfg.maxStates then
        let t1 ← IO.monoNanosNow
        return {
          verdict := .budgetExceeded
          stats := { generated, distinct := states.size, queued := states.size,
                     maxDepth := maxD, bfsNs := t1 - t0, totalNs := t1 - t0 }
        }
  -- Main FIFO BFS loop (guarantees shortest safety and deadlock traces).
  let mut head : Nat := 0
  while hHead : head < states.size do
    let s := states[head]
    let d := depths[head]!
    let u := head
    head := head + 1
    if let some lim := cfg.maxDepth then
      if d ≥ lim then
        continue
    let succs := E.actions s
    if cfg.checkDeadlock && succs.isEmpty && !cfg.isQuiescent s then
      let t1 ← IO.monoNanosNow
      let tr := reconstructTrace states parent parentAct u
      return {
        verdict := .deadlock tr
        stats := { generated, distinct := states.size, queued := states.size - head,
                   maxDepth := maxD, bfsNs := t1 - t0, totalNs := t1 - t0 }
      }
    let mut uEdges : Array FairEdge := if needGraph then Array.mkEmpty succs.size else #[]
    let mut uEnWf : Nat := 0
    let mut uEnSf : Nat := 0
    for (a, sRaw') in succs do
      generated := generated + 1
      if hasActs then
        if let some badAct := checkActs cfg.actionProps s a sRaw' then
          let t1 ← IO.monoNanosNow
          let tr := (reconstructTrace states parent parentAct u).push (some a, sRaw')
          return {
            verdict := .actionViolation badAct tr
            stats := { generated, distinct := states.size, queued := states.size - head,
                       maxDepth := max maxD (d + 1), bfsNs := t1 - t0, totalNs := t1 - t0 }
          }
      let s' := match E.canon? with | some c => c sRaw' | none => sRaw'
      let nextId := states.size
      let (prev?, seen') := seen.getThenInsertIfNew? s' nextId
      seen := seen'
      let vId := prev?.getD nextId
      if prev?.isNone then
        let d' := d + 1
        if d' > maxD then maxD := d'
        states := states.push s'
        parent := parent.push u
        parentAct := parentAct.push (some a)
        depths := depths.push d'
        if hasInvs then
          if let some badName := checkInvs cfg.invariants s' then
            let t1 ← IO.monoNanosNow
            let tr := reconstructTrace states parent parentAct nextId
            return {
              verdict := .invariantViolation badName tr
              stats := { generated, distinct := states.size, queued := states.size - head,
                         maxDepth := maxD, bfsNs := t1 - t0, totalNs := t1 - t0 }
            }
        if states.size > cfg.maxStates then
          let t1 ← IO.monoNanosNow
          return {
            verdict := .budgetExceeded
            stats := { generated, distinct := states.size, queued := states.size - head,
                       maxDepth := maxD, bfsNs := t1 - t0, totalNs := t1 - t0 }
          }
      if needGraph && vId != u then
        let (wm, sm) := actionFairMasks E a
        uEnWf := uEnWf ||| wm
        uEnSf := uEnSf ||| sm
        uEdges := uEdges.push { dst := vId, wfMask := wm, sfMask := sm }
    if needGraph then
      adj := adj.push uEdges
      enWf := enWf.push uEnWf
      enSf := enSf.push uEnSf
  let tBfs ← IO.monoNanosNow
  if needGraph then
    let G : FairGraph := {
      numStates := states.size
      numWf := E.wfGroups.size
      numSf := E.sfGroups.size
      adj, enWf, enSf
    }
    runLivenessPhase E cfg G states parent generated maxD t0 tBfs
  else
    return {
      verdict := .ok
      stats := { generated, distinct := states.size, queued := 0, maxDepth := maxD,
                 bfsNs := tBfs - t0, totalNs := tBfs - t0 }
    }

/-! ### Formatting helpers -/

/-- Format nanoseconds as milliseconds with two decimal places. -/
def fmtMs (ns : Nat) : String :=
  let hundredths := (ns + 5_000) / 10_000
  let whole := hundredths / 100
  let frac := hundredths % 100
  let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
  s!"{whole}.{fracStr} ms"

/-- Compute integer rate (items per second) from `count` and elapsed nanoseconds `ns`. -/
def ratePerSec (count ns : Nat) : Nat :=
  if ns == 0 then 0 else (count * 1_000_000_000) / ns

/-- Format a 1-indexed diff-trace, optionally annotating a liveness trigger and loop. -/
def formatTrace {σ Act : Type} (E : ExecSpec σ Act)
    (trace : Array (Option Act × σ)) (loopInfo? : Option (Nat × Nat × Bool) := none) : String :=
  Id.run do
    let mut lines : Array String := #[]
    for h : i in *...trace.size do
      let (act?, s) := trace[i]
      let lbl := match act? with
        | none => "<Initial predicate>"
        | some a => s!"<{E.actLabel a}>"
      let tag := match loopInfo? with
        | some (trig, ls, _) =>
          (if i == trig then " [P holds]" else "") ++
          (if i == ls then " [loop start]" else "")
        | none => ""
      lines := lines.push s!"State {i + 1}: {lbl}{tag}"
      if i == 0 then
        lines := lines.push (E.showState s)
      else
        match trace[i - 1]? with
        | some (_, prev) => lines := lines.push (E.diffState prev s)
        | none => lines := lines.push (E.showState s)
    if let some (_, ls, isStutter) := loopInfo? then
      if isStutter then
        lines := lines.push s!"Stuttering forever at state {ls + 1}"
      else
        lines := lines.push s!"Back to state {ls + 1} (matches state {trace.size})"
    return String.intercalate "\n" lines.toList

/-- Short machine-readable verdict tag. -/
def CheckVerdict.tag {σ Act : Type} : CheckVerdict σ Act → String
  | .ok => "PASS"
  | .invariantViolation n _ => s!"VIOLATED(inv:{n})"
  | .actionViolation n _ => s!"VIOLATED(act:{n})"
  | .deadlock _ => "VIOLATED(deadlock)"
  | .livenessLasso n _ _ _ st v =>
    let kind := if st then "stutter" else "lasso"
    let vtag := if v then "verified" else "UNVERIFIED"
    s!"VIOLATED(live:{n},{kind},{vtag})"
  | .budgetExceeded => "BUDGET_EXCEEDED"
  | .configError m => s!"CONFIG_ERROR({m})"

/-- Number of states in the counterexample trace, if one was produced. -/
def CheckVerdict.traceLen? {σ Act : Type} : CheckVerdict σ Act → Option Nat
  | .invariantViolation _ tr | .actionViolation _ tr | .deadlock tr
  | .livenessLasso _ tr _ _ _ _ => some tr.size
  | _ => none

/-- Format a compact one-line summary with BFS-phase throughput. -/
def formatSummary {σ Act : Type} (label : String) (res : CheckResult σ Act) : String :=
  let st := res.stats
  let gRate := ratePerSec st.generated st.bfsNs
  let dRate := ratePerSec st.distinct st.bfsNs
  let tStr := match res.verdict.traceLen? with
    | some k => s!" trace={k}"
    | none => ""
  let lStr := if st.checkedLiveness then
    s!" live={fmtMs st.livenessNs} sccs={st.sccsChecked}/{st.subSccRounds}" else ""
  s!"[{res.verdict.tag}] {label}: gen={st.generated} dist={st.distinct} \
    depth={st.maxDepth}{tStr} bfs={fmtMs st.bfsNs}{lStr} total={fmtMs st.totalNs} \
    ({gRate} gen/s, {dRate} dist/s)"

/-- Format a full report (summary line plus optional diff-trace). -/
def formatResult {σ Act : Type} (label : String) (E : ExecSpec σ Act)
    (res : CheckResult σ Act) (showTrace : Bool := true) : String :=
  let hdr := formatSummary label res
  if !showTrace then hdr
  else match res.verdict with
    | .invariantViolation _ tr | .actionViolation _ tr | .deadlock tr =>
      hdr ++ "\n" ++ formatTrace E tr
    | .livenessLasso _ tr trig ls isSt _ =>
      hdr ++ "\n" ++ formatTrace E tr (some (trig, ls, isSt))
    | _ => hdr

/-- Run an ablation sweep over named configurations and return a Markdown table. -/
def runAblation {Cfg σ Act : Type} [BEq σ] [Hashable σ]
    (mkSpec : Cfg → ExecSpec σ Act) (mkCfg : Cfg → CheckConfig σ Act)
    (cases : Array (String × Cfg)) : IO String := do
  let mut rows : Array String := #[
    "| Case | Verdict | Gen | Dist | Depth | Trace | Total |",
    "| :--- | :--- | ---: | ---: | ---: | ---: | ---: |"
  ]
  for (name, c) in cases do
    let res ← checkSpec (mkSpec c) (mkCfg c)
    let tr := match res.verdict.traceLen? with | some k => toString k | none => "-"
    rows := rows.push
      s!"| `{name}` | {res.verdict.tag} | {res.stats.generated} | {res.stats.distinct} \
        | {res.stats.maxDepth} | {tr} | {fmtMs res.stats.totalNs} |"
  return String.intercalate "\n" rows.toList

end CslibFrontierCheck

end
