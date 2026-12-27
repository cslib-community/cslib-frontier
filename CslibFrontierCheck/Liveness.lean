/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (standalone zero-TCB explicit-state checker)

public import CslibFrontierCheck.Exec
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Iterative Tarjan SCC and worklist Streett `P ~> Q` liveness checker

Unaudited, zero-TCB explicit-state liveness engine (strictly outside `CslibFrontier`).
Depends only on `Init`, `Std.Data.HashMap`, `Std.Data.HashSet`, and
`CslibFrontierCheck.Exec`, with no `Mathlib`, `Cslib`, or `Lean` imports.

Checks `P ~> Q` (`ExecLeadsTo`) over a finite reachable transition graph with implicit
stuttering, weak fairness (`WF`), and strong fairness (`SF`), where fairness is evaluated
over non-stuttering transitions (`s' != s`):

1. Compute `U`, the states reachable from `{s | P s && !Q s}` within `{s | !Q s}`, via
   multi-source BFS (storing `uParent` so the stem `init ->* p ->* v` visits `p` in
   `P \ Q` and never enters `Q` afterward).
2. **Implicit stuttering:** if any `s` in `U` has `enWf[s] == 0 && enSf[s] == 0` in the
   full graph `G` (including edges entering `Q`), return a stuttering lasso ending at `s`.
3. **Fair non-stuttering cycle:** run iterative Tarjan strongly connected component (SCC)
   decomposition ([Tarjan1972]) and worklist-based Streett elimination on the
   non-stuttering subgraph induced by `U`:
   * discard any SCC `C` where a `WF` group is enabled at every `s` in `C` yet has no
     taken edge inside `C`;
   * if any `SF` group has no taken edge inside `C` yet is enabled at some `s` in `C`,
     remove every node of `C` where any such `SF` group is enabled and push the remainder
     back onto the worklist;
   * otherwise `C` is a fair SCC; extract a fair closed walk inside `C` satisfying every
     `WF` and `SF` obligation.

Fairness-group bitmasks use arbitrary-precision `Nat`, so there is no 64-group cap.
Extracted lassos are independently checked against `ExecSpec.actions` by `verifyLasso`.

## Main definitions

* `CslibFrontierCheck.FairEdge`: non-stuttering edge carrying `WF` and `SF` bitmasks.
* `CslibFrontierCheck.FairGraph`: compact reachable non-stuttering graph for liveness.
* `CslibFrontierCheck.RawLasso`: state-index lasso witness returned by `checkLeadsTo`.
* `CslibFrontierCheck.LivenessStats`: SCC and Streett-round counters.
* `CslibFrontierCheck.actionFairMasks`: compute `(wfMask, sfMask)` for an action.
* `CslibFrontierCheck.checkLeadsTo`: check one `ExecLeadsTo` property on a `FairGraph`.
* `CslibFrontierCheck.verifyLasso`: independently re-check a lasso against `ExecSpec`.

## References

* [R. Tarjan, *Depth-First Search and Linear Graph Algorithms*][Tarjan1972]
-/

public section

namespace CslibFrontierCheck

/-- A non-stuttering directed edge with `WF` and `SF` group bitmasks. -/
structure FairEdge where
  /-- Target state index in the reachable-state array. -/
  dst : Nat
  /-- Bitmask of weak-fairness groups containing this transition's action. -/
  wfMask : Nat
  /-- Bitmask of strong-fairness groups containing this transition's action. -/
  sfMask : Nat
  deriving @[expose] DecidableEq, Inhabited, Repr

/-- Compact reachable non-stuttering graph collected during BFS for liveness checking. -/
structure FairGraph where
  /-- Total number of reachable states. -/
  numStates : Nat
  /-- Number of weak-fairness groups. -/
  numWf : Nat
  /-- Number of strong-fairness groups. -/
  numSf : Nat
  /-- Non-stuttering outgoing edges (`e.dst != u`) for each state `u`. -/
  adj : Array (Array FairEdge)
  /-- Bitmask of `WF` groups enabled at `u` in the full graph (including edges into `Q`). -/
  enWf : Array Nat
  /-- Bitmask of `SF` groups enabled at `u` in the full graph (including edges into `Q`). -/
  enSf : Array Nat

/-- State-index lasso witness returned by `checkLeadsTo`. -/
structure RawLasso where
  /-- State-index sequence `init ->* p ->* v₀` (and `->* v₀` again when `!isStutter`). -/
  nodes : Array Nat
  /-- Index in `nodes` of the triggering state `p` where `P` holds and `Q` does not. -/
  triggerIdx : Nat
  /-- Index in `nodes` where the loop begins (`nodes.back! == nodes[loopStart]!` when
  `!isStutter`). -/
  loopStart : Nat
  /-- `true` iff the counterexample loops by infinite stuttering at `nodes[loopStart]!`. -/
  isStutter : Bool
  /-- Required `(wfMask, sfMask)` hint for each transition `i -> i + 1` on the loop. -/
  reqEdgeMasks : Array (Nat × Nat) := #[]
  deriving Inhabited, Repr

/-- Counters recorded during a `P ~> Q` liveness check. -/
structure LivenessStats where
  /-- Total SCCs inspected across all Tarjan invocations (including trivial SCCs). -/
  sccsChecked : Nat := 0
  /-- Number of Tarjan/Streett sub-SCC worklist rounds executed. -/
  subSccRounds : Nat := 0
  deriving Inhabited, Repr

/-- Iterative Tarjan SCC over a locally indexed subgraph `0 .. m - 1`.
Uses `m` as the unvisited sentinel (all valid discovery times are `< m`).
Returns only non-trivial SCCs (`size ≥ 2`, since `FairGraph` excludes self-loops),
each as an array of local indices, together with the total SCC count visited. -/
private def tarjanLocal (m : Nat) (localAdj : Array (Array Nat)) :
    Array (Array Nat) × Nat := Id.run do
  let unvisited := m
  let mut disc : Array Nat := Array.replicate m unvisited
  let mut low : Array Nat := Array.replicate m 0
  let mut onStack : Array Bool := Array.replicate m false
  let mut tarjanStack : Array Nat := #[]
  let mut timer : Nat := 0
  let mut sccs : Array (Array Nat) := #[]
  let mut totalSccs : Nat := 0
  let mut callStack : Array (Nat × Nat) := #[]
  for root in *...m do
    if disc[root]! == unvisited then
      disc := disc.set! root timer
      low := low.set! root timer
      timer := timer + 1
      tarjanStack := tarjanStack.push root
      onStack := onStack.set! root true
      callStack := callStack.push (root, 0)
      while !callStack.isEmpty do
        let (u, ni) := callStack.back!
        let nbrs := localAdj[u]!
        if ni < nbrs.size then
          callStack := callStack.set! (callStack.size - 1) (u, ni + 1)
          let v := nbrs[ni]!
          if disc[v]! == unvisited then
            disc := disc.set! v timer
            low := low.set! v timer
            timer := timer + 1
            tarjanStack := tarjanStack.push v
            onStack := onStack.set! v true
            callStack := callStack.push (v, 0)
          else if onStack[v]! then
            let lu := low[u]!
            let dv := disc[v]!
            if dv < lu then
              low := low.set! u dv
        else
          callStack := callStack.pop
          if !callStack.isEmpty then
            let (p, _) := callStack.back!
            let lp := low[p]!
            let lu := low[u]!
            if lu < lp then
              low := low.set! p lu
          if low[u]! == disc[u]! then
            totalSccs := totalSccs + 1
            let mut comp : Array Nat := #[]
            let mut done := false
            while !done && !tarjanStack.isEmpty do
              let w := tarjanStack.back!
              tarjanStack := tarjanStack.pop
              onStack := onStack.set! w false
              comp := comp.push w
              if w == u then
                done := true
            if comp.size ≥ 2 then
              sccs := sccs.push comp
  return (sccs, totalSccs)

/-- Build local `0 .. m - 1` adjacency for `nodes` inside `G`, using a dense lookup table
when `nodes` is at least a quarter of `G` and a `HashMap` otherwise so Streett sub-SCC
rounds stay `O(|C| + |E(C)|)`. -/
private def buildLocalAdj (G : FairGraph) (nodes : Array Nat) : Array (Array Nat) := Id.run do
  let m := nodes.size
  let mut localAdj : Array (Array Nat) := Array.mkEmpty m
  if m * 4 ≥ G.numStates then
    let mut g2l : Array Nat := Array.replicate G.numStates m
    for i in *...m do
      g2l := g2l.set! nodes[i]! i
    for i in *...m do
      let u := nodes[i]!
      let mut nbrs : Array Nat := #[]
      for e in G.adj[u]! do
        let lv := g2l[e.dst]!
        if lv != m then
          nbrs := nbrs.push lv
      localAdj := localAdj.push nbrs
  else
    let mut g2l : Std.HashMap Nat Nat := Std.HashMap.emptyWithCapacity (m * 2 + 8)
    for i in *...m do
      g2l := g2l.insert nodes[i]! i
    for i in *...m do
      let u := nodes[i]!
      let mut nbrs : Array Nat := #[]
      for e in G.adj[u]! do
        if let some lv := g2l[e.dst]? then
          nbrs := nbrs.push lv
      localAdj := localAdj.push nbrs
  return localAdj

/-- Aggregated fairness-group bitmasks across a candidate SCC. -/
private structure SccMasks where
  wfAllEn : Nat
  sfAnyEn : Nat
  wfTaken : Nat
  sfTaken : Nat

/-- Aggregate enabledness and taken-edge bitmasks over `comp`, using a dense `Array Bool`
when `comp` is large and a `HashSet` when `comp` is small. -/
private def aggregateSccMasks (G : FairGraph) (comp : Array Nat) (allWfMask : Nat) :
    SccMasks := Id.run do
  let mut wfAllEn := allWfMask
  let mut sfAnyEn := 0
  let mut wfTaken := 0
  let mut sfTaken := 0
  if comp.size * 4 ≥ G.numStates then
    let mut inComp : Array Bool := Array.replicate G.numStates false
    for u in comp do
      inComp := inComp.set! u true
    for u in comp do
      wfAllEn := wfAllEn &&& G.enWf[u]!
      sfAnyEn := sfAnyEn ||| G.enSf[u]!
      for e in G.adj[u]! do
        if inComp[e.dst]! then
          wfTaken := wfTaken ||| e.wfMask
          sfTaken := sfTaken ||| e.sfMask
  else
    let mut inComp : Std.HashSet Nat := Std.HashSet.emptyWithCapacity (comp.size * 2 + 8)
    for u in comp do
      inComp := inComp.insert u
    for u in comp do
      wfAllEn := wfAllEn &&& G.enWf[u]!
      sfAnyEn := sfAnyEn ||| G.enSf[u]!
      for e in G.adj[u]! do
        if inComp.contains e.dst then
          wfTaken := wfTaken ||| e.wfMask
          sfTaken := sfTaken ||| e.sfMask
  return { wfAllEn, sfAnyEn, wfTaken, sfTaken }

/-- Worklist-based Streett SCC search on the non-stuttering subgraph induced by
`initNodes`. Returns `some comp` (global node IDs of a fair non-trivial SCC) if one
exists. -/
private def findFairSCC (G : FairGraph) (initNodes : Array Nat) :
    Option (Array Nat) × LivenessStats := Id.run do
  if initNodes.size < 2 then
    return (none, {})
  let allWfMask : Nat := (1 <<< G.numWf) - 1
  let allSfMask : Nat := (1 <<< G.numSf) - 1
  let mut worklist : Array (Array Nat) := #[initNodes]
  let mut stats : LivenessStats := {}
  while !worklist.isEmpty do
    let sub := worklist.back!
    worklist := worklist.pop
    if sub.size < 2 then
      continue
    stats := { stats with subSccRounds := stats.subSccRounds + 1 }
    let localAdj := buildLocalAdj G sub
    let (sccs, cnt) := tarjanLocal sub.size localAdj
    stats := { stats with sccsChecked := stats.sccsChecked + cnt }
    for lcomp in sccs do
      let comp := lcomp.map fun i => sub[i]!
      let ms := aggregateSccMasks G comp allWfMask
      -- Any WF group enabled at every node of `comp` with no internal edge kills all sub-SCCs.
      let wfViol := ms.wfAllEn &&& (allWfMask ^^^ (ms.wfTaken &&& allWfMask))
      if wfViol != 0 then
        continue
      -- Any SF group enabled at some node of `comp` with no internal edge prunes those nodes.
      let sfViol := ms.sfAnyEn &&& (allSfMask ^^^ (ms.sfTaken &&& allSfMask))
      if sfViol != 0 then
        let mut pruned : Array Nat := #[]
        for u in comp do
          if (G.enSf[u]! &&& sfViol) == 0 then
            pruned := pruned.push u
        if pruned.size ≥ 2 then
          worklist := worklist.push pruned
      else
        return (some comp, stats)
  return (none, stats)

/-- Shortest path from `src` to `dst` strictly inside `inComp`, returning the node
sequence excluding `src` and including `dst` (or `#[]` when `src == dst`). -/
private def bfsInComp (G : FairGraph) (inComp : Std.HashSet Nat) (src dst : Nat) :
    Array Nat := Id.run do
  if src == dst then return #[]
  let mut parent : Std.HashMap Nat Nat := Std.HashMap.emptyWithCapacity 32
  parent := parent.insert src src
  let mut q : Array Nat := #[src]
  let mut head := 0
  let mut found := false
  while head < q.size && !found do
    let u := q[head]!
    head := head + 1
    for e in G.adj[u]! do
      if inComp.contains e.dst && !parent.contains e.dst then
        parent := parent.insert e.dst u
        if e.dst == dst then
          found := true
          break
        q := q.push e.dst
  if !found then return #[]
  let mut rev : Array Nat := #[]
  let mut cur := dst
  let mut guard := inComp.size + 1
  while cur != src && guard > 0 do
    guard := guard - 1
    rev := rev.push cur
    cur := parent.getD cur src
  return rev.reverse

/-- Running accumulator while building a fair closed walk inside a fair SCC. -/
private structure WalkState where
  cur : Nat
  walk : Array Nat
  masks : Array (Nat × Nat)
  visitedWfNotEn : Nat
  takenWf : Nat
  takenSf : Nat
  visitedSfEn : Nat

/-- Extend `st` by one explicit edge `e` inside `G`. -/
private def WalkState.stepEdge (G : FairGraph) (allWf : Nat) (st : WalkState)
    (e : FairEdge) : WalkState :=
  { cur := e.dst
    walk := st.walk.push e.dst
    masks := st.masks.push (e.wfMask, e.sfMask)
    visitedWfNotEn := st.visitedWfNotEn ||| (allWf ^^^ (G.enWf[e.dst]! &&& allWf))
    takenWf := st.takenWf ||| e.wfMask
    takenSf := st.takenSf ||| e.sfMask
    visitedSfEn := st.visitedSfEn ||| G.enSf[e.dst]! }

/-- Extend `st` along a shortest path inside `inComp` to `target`. -/
private def WalkState.appendPath (G : FairGraph) (inComp : Std.HashSet Nat) (allWf : Nat)
    (st : WalkState) (target : Nat) : WalkState := Id.run do
  let path := bfsInComp G inComp st.cur target
  let mut acc := st
  for nxt in path do
    let mut chosen : FairEdge := { dst := nxt, wfMask := 0, sfMask := 0 }
    for e in G.adj[acc.cur]! do
      if e.dst == nxt then
        chosen := e
        break
    acc := acc.stepEdge G allWf chosen
  return acc

/-- Find an edge `(u, e)` inside `comp` whose mask satisfies `pred`. -/
private def findCompEdge (G : FairGraph) (comp : Array Nat) (inComp : Std.HashSet Nat)
    (pred : FairEdge → Bool) : Option (Nat × FairEdge) := Id.run do
  for u in comp do
    for e in G.adj[u]! do
      if inComp.contains e.dst && pred e then
        return some (u, e)
  return none

/-- Extract a fair closed walk inside a fair SCC `comp` starting and ending at `entry`.
Returns `(walkNodesExcludingStart, reqEdgeMasks)`. -/
private def extractFairCycle (G : FairGraph) (comp : Array Nat) (entry : Nat) :
    Array Nat × Array (Nat × Nat) := Id.run do
  let allWf := (1 <<< G.numWf) - 1
  let mut inComp : Std.HashSet Nat := Std.HashSet.emptyWithCapacity (comp.size * 2 + 8)
  for u in comp do
    inComp := inComp.insert u
  let mut st : WalkState := {
    cur := entry
    walk := #[]
    masks := #[]
    visitedWfNotEn := allWf ^^^ (G.enWf[entry]! &&& allWf)
    takenWf := 0
    takenSf := 0
    visitedSfEn := G.enSf[entry]!
  }
  -- Ensure every WF group is either disabled somewhere on the walk or taken.
  for g in *...G.numWf do
    let bit := 1 <<< g
    if (st.visitedWfNotEn &&& bit) == 0 && (st.takenWf &&& bit) == 0 then
      match comp.find? (fun u => (G.enWf[u]! &&& bit) == 0) with
      | some u => st := st.appendPath G inComp allWf u
      | none =>
        if let some (u, e) := findCompEdge G comp inComp (fun e => (e.wfMask &&& bit) != 0) then
          st := (st.appendPath G inComp allWf u).stepEdge G allWf e
  -- Ensure at least one non-stuttering edge, then close back to `entry`.
  if st.walk.isEmpty then
    if let some e := G.adj[entry]!.find? (fun e => inComp.contains e.dst) then
      st := st.stepEdge G allWf e
  st := st.appendPath G inComp allWf entry
  -- Discharge any SF group enabled along the walk (including on closing paths) until
  -- fixed point; each round permanently adds at least one bit to `takenSf`.
  let mut sfGuard := G.numSf + 1
  while sfGuard > 0 do
    sfGuard := sfGuard - 1
    let mut need? : Option Nat := none
    for g in *...G.numSf do
      let bit := 1 <<< g
      if (st.visitedSfEn &&& bit) != 0 && (st.takenSf &&& bit) == 0 then
        need? := some bit
        break
    match need? with
    | none => break
    | some bit =>
      match findCompEdge G comp inComp (fun e => (e.sfMask &&& bit) != 0) with
      | some (u, e) =>
        st := ((st.appendPath G inComp allWf u).stepEdge G allWf e).appendPath G inComp allWf entry
      | none => break
  return (st.walk, st.masks)

/-- Reconstruct a path from an initial state to `target` using the global BFS `parent`
array. -/
private def reconstructGlobal (parent : Array Nat) (target : Nat) : Array Nat := Id.run do
  let mut rev : Array Nat := #[]
  let mut cur := target
  let mut guard := parent.size + 1
  while guard > 0 do
    guard := guard - 1
    rev := rev.push cur
    let p := parent[cur]!
    if p == cur then break
    cur := p
  return rev.reverse

/-- Reconstruct the full stem `init ->* p ->* v` and the index of the trigger state `p`. -/
private def buildStem (n : Nat) (globalParent uParent : Array Nat) (v : Nat) :
    Array Nat × Nat := Id.run do
  let mut uRev : Array Nat := #[]
  let mut cur := v
  let mut guard := n + 1
  while guard > 0 do
    guard := guard - 1
    let p := uParent[cur]!
    if p == cur then break
    uRev := uRev.push cur
    cur := p
  let pre := reconstructGlobal globalParent cur
  return (pre ++ uRev.reverse, pre.size - 1)

/-- Check a single `P ~> Q` property on a fully explored `FairGraph`. -/
def checkLeadsTo {σ : Type} (G : FairGraph) (states : Array σ) (globalParent : Array Nat)
    (prop : ExecLeadsTo σ) : Option RawLasso × LivenessStats := Id.run do
  let n := G.numStates
  let mut isQ : Array Bool := Array.mkEmpty n
  for i in *...n do
    if hi : i < states.size then
      isQ := isQ.push (prop.rhs states[i])
    else
      isQ := isQ.push false
  -- Multi-source BFS inside `V \ Q` starting from `P \ Q` (`n` is the unvisited sentinel).
  let mut uParent : Array Nat := Array.replicate n n
  let mut uDist : Array Nat := Array.replicate n n
  let mut uNodes : Array Nat := #[]
  for i in *...n do
    if hi : i < states.size then
      if !isQ[i]! && prop.lhs states[i] then
        uParent := uParent.set! i i
        uDist := uDist.set! i 0
        uNodes := uNodes.push i
  let mut head := 0
  while head < uNodes.size do
    let u := uNodes[head]!
    head := head + 1
    let du := uDist[u]!
    for e in G.adj[u]! do
      let v := e.dst
      if !isQ[v]! && uParent[v]! == n then
        uParent := uParent.set! v u
        uDist := uDist.set! v (du + 1)
        uNodes := uNodes.push v
  -- Case 1: implicit stuttering at a state in `U` with no enabled fair action.
  for u in uNodes do
    if G.enWf[u]! == 0 && G.enSf[u]! == 0 then
      let (stem, trigIdx) := buildStem n globalParent uParent u
      return (some {
        nodes := stem
        triggerIdx := trigIdx
        loopStart := stem.size - 1
        isStutter := true
      }, {})
  -- Case 2: fair non-trivial SCC in the non-stuttering subgraph induced by `U`.
  let (fair?, stats) := findFairSCC G uNodes
  match fair? with
  | none => return (none, stats)
  | some comp =>
    let mut entry := comp[0]!
    for u in comp do
      if uDist[u]! < uDist[entry]! then
        entry := u
    let (stem, trigIdx) := buildStem n globalParent uParent entry
    let loopStart := stem.size - 1
    let (cycle, masks) := extractFairCycle G comp entry
    return (some {
      nodes := stem ++ cycle
      triggerIdx := trigIdx
      loopStart := loopStart
      isStutter := false
      reqEdgeMasks := masks
    }, stats)

/-- Compute the `(wfMask, sfMask)` bitmask pair for an action `a` under `E`. -/
@[expose]
def actionFairMasks {σ Act : Type} (E : ExecSpec σ Act) (a : Act) : Nat × Nat := Id.run do
  let mut wm : Nat := 0
  for h : i in *...E.wfGroups.size do
    if E.wfGroups[i].mem a then
      wm := wm ||| (1 <<< i)
  let mut sm : Nat := 0
  for h : i in *...E.sfGroups.size do
    if E.sfGroups[i].mem a then
      sm := sm ||| (1 <<< i)
  return (wm, sm)

/-- Compute the `(wfMask, sfMask)` of non-stuttering actions enabled at `s` in `E`. -/
@[expose]
def enabledFairMasks {σ Act : Type} [BEq σ] (E : ExecSpec σ Act) (s : σ) : Nat × Nat := Id.run do
  let mut wm := 0
  let mut sm := 0
  for (a, t) in E.actions s do
    if t != s then
      let (w, sf) := actionFairMasks E a
      wm := wm ||| w
      sm := sm ||| sf
  return (wm, sm)

/-- Independently verify a reconstructed lasso directly against `E.inits` and `E.actions`.

Checks initial-state membership, `triggerIdx ≤ loopStart < trace.size`, `prop.lhs` at
`triggerIdx`, `!prop.rhs` from `triggerIdx` onward, existence of every transition in
`E.actions` (with a present action label after index `0`), loop closure (or zero enabled
fair groups when `isStutter`), and weak/strong fairness across the loop. -/
@[expose]
def verifyLasso {σ Act : Type} [BEq σ] (E : ExecSpec σ Act) (prop : ExecLeadsTo σ)
    (trace : Array (Option Act × σ)) (triggerIdx loopStart : Nat) (isStutter : Bool) : Bool :=
  Id.run do
    let some (none, s0) := trace[0]? | return false
    if !E.inits.contains s0 then return false
    if triggerIdx ≥ trace.size || loopStart ≥ trace.size || triggerIdx > loopStart then
      return false
    let some (_, sTrig) := trace[triggerIdx]? | return false
    if !prop.lhs sTrig then return false
    for j in triggerIdx...trace.size do
      let some (_, sj) := trace[j]? | return false
      if prop.rhs sj then return false
    for i in *...(trace.size - 1) do
      let some (_, s) := trace[i]? | return false
      let some (some _, s') := trace[i + 1]? | return false
      if !(E.actions s).any (fun (_, t) => t == s') then return false
    if isStutter then
      if loopStart != trace.size - 1 then return false
      let some (_, sLoop) := trace[loopStart]? | return false
      let (wm, sm) := enabledFairMasks E sLoop
      return wm == 0 && sm == 0
    if loopStart + 1 ≥ trace.size then return false
    let some (_, sLast) := trace[trace.size - 1]? | return false
    let some (_, sLoop) := trace[loopStart]? | return false
    if sLast != sLoop then return false
    let allWf := (1 <<< E.wfGroups.size) - 1
    let allSf := (1 <<< E.sfGroups.size) - 1
    let mut wfAllEn := allWf
    let mut sfAnyEn := 0
    let mut wfTaken := 0
    let mut sfTaken := 0
    let mut hasNonStutter := false
    for j in loopStart...(trace.size - 1) do
      let some (_, s) := trace[j]? | return false
      let some (some a, s') := trace[j + 1]? | return false
      let (ew, es) := enabledFairMasks E s
      wfAllEn := wfAllEn &&& ew
      sfAnyEn := sfAnyEn ||| es
      if s' != s then
        hasNonStutter := true
        let (tw, ts) := actionFairMasks E a
        let edgeOk := (E.actions s).any fun (a', t) =>
          t == s' &&
            let (w', sf') := actionFairMasks E a'
            (w' &&& tw) == tw && (sf' &&& ts) == ts
        if !edgeOk then return false
        wfTaken := wfTaken ||| tw
        sfTaken := sfTaken ||| ts
    if !hasNonStutter then return false
    let wfOk := (wfAllEn &&& (allWf ^^^ (wfTaken &&& allWf))) == 0
    let sfOk := (sfAnyEn &&& (allSf ^^^ (sfTaken &&& allSf))) == 0
    return wfOk && sfOk

end CslibFrontierCheck

end
