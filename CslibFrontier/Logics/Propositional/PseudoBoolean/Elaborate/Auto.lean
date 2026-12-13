/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Pol

/-!
# Autoproving of subproof goals and solution completion

Internal autoproving logic (§5.5 of the VeriPB/CakePB documentation) for `red`, `dom`, checked
deletions, `obju`, and preserved-set changes, together with core-engine switching and logged
solution completion (`Cslib.Logic.PL.VeriPB.Elab`). Plain-imported by `Elaborate.Core`.
-/

public section

namespace Cslib.Logic.PL.VeriPB.Elab

open PBConstr

/-- A goal to prove: its label, its premises, the goal constraint when the premise is its
negation, and, for the goal `D|ω` of a database constraint `D`, the augmented number of `D`. -/
abbrev Goal := GoalId × List PBConstr × Option PBConstr × Option ℕ

/-- The canonical form `k` with the assignment `ρ` substituted, as VeriPB 3.0.2 substitutes the
propagated assignment (`PBConstraint::substitute`): a true term is dropped and lowers the degree,
a false term is dropped. A negative degree becomes `0`, which changes no answer of `implies`: a
constraint of degree at most `0` is trivial as a target and implies no non-trivial target. -/
private def substKey (ρ : Std.HashMap ℕ Bool) (k : Key) : Key := Id.run do
  let mut ts : Array KTerm := .mkEmpty k.terms.size
  let mut d := k.degree
  for t in k.terms do
    match ρ[t.var]? with
    | some b => if b == t.pos then d := d - t.coeff
    | none => ts := ts.push t
  return ⟨ts, d⟩

/-- `implies (substKey ρ s) t`, without building the substituted constraint; `tm` maps the
literals of `t` to their coefficients. -/
private def substImplies (ρ : Std.HashMap ℕ Bool) (tm : Std.HashMap (ℕ × Bool) ℕ) (s t : Key) :
    Bool := Id.run do
  if t.degree == 0 then return true
  let mut d := s.degree
  let mut sum := 0
  for x in s.terms do
    match ρ[x.var]? with
    | some b => if b == x.pos then d := d - x.coeff
    | none => sum := sum + x.coeff
  if sum < d then return true
  let mut cost : ℤ := (t.degree : ℤ) - d
  if cost > 0 then return false
  for x in s.terms do
    if ρ.contains x.var then continue
    match tm[(x.var, x.pos)]? with
    | some b => if x.coeff > b && b < t.degree then cost := cost + (x.coeff - b)
    | none => cost := cost + x.coeff
    if cost > 0 then return false
  return true

/-- The largest coefficient of a canonical form, at least `1`. -/
private def maxCoeff (k : Key) : ℕ := k.terms.foldl (fun m t => max m t.coeff) 1

namespace St

/-- The goal `G` is covered without a subproof in the kernel format (§5.5.1): it is trivially true
after normalization, or weakly syntactically implied by `negC`, or, for a database goal (`db`), it
is, up to the order of terms, a live constraint numbered below `start`, a core constraint if
`core`. (The Lean checker also accepts the last case for `#k` goals and `obju`; CakePB does not, so
such goals get a subproof.) -/
def covered (S : St) (start : ℕ) (core db : Bool) (negC : Option PBConstr)
    (G : PBConstr) : EM Bool := do
  if G.normalize.degree == 0 then return true
  if negC.any (weakImplies · G) then return true
  if !db then return false
  return (← S.findBelow start core G).isSome

/-- **The refutation of `¬G` by syntactic implication**: kernel operations that derive `t` from the
premise `e` (`impOps`), after adding `M` times the units `u` (canonical form and kernel number;
`M` the largest coefficient of `e`), which substitutes them into `e`, and then add `¬G` (kernel
number `pk`) and `M'` times the units (`M'` the largest coefficient of `G`), a contradiction if
`t` is `G` with the units substituted. As VeriPB 3.0.2 elaborates the autoproving of a
substituted implication (`write_substituted_implication_subproof`), whose `ia` step becomes the
weakening, saturation and literal axioms of `impOps`. `none` if the result is not a
contradiction. -/
private def implRefute (S : St) (e : Entry) (G : PBConstr) (t : Key) (pk : ℕ)
    (u : Option (Key × ℕ)) : EM (Option (List PolOp)) := do
  let v₀ : PVal := match u with
    | some (ku, ui) =>
      let m := maxCoeff e.key
      ⟨fadd e.key (fmul ku m), #[.id e.kid, .id ui, .mul m, .add]⟩
    | none => ⟨e.key, #[.id e.kid]⟩
  let v := impOps v₀ t (← S.lowerVar (e.c.terms ++ G.terms))
  if v.k != t then return none
  let negG := keyOf G.negate
  let (w, ops) : Key × Array PolOp := match u with
    | some (ku, ui) =>
      let m := maxCoeff (keyOf G)
      (fadd negG (fmul ku m), #[.id pk, .id ui, .mul m, .add])
    | none => (negG, #[.id pk])
  if !(fadd v.k w).isContradiction then return none
  return some (v.ops ++ ops |>.push .add).toList

/-- **Autoproving by syntactic implication** (§5.5.2; VeriPB 3.0.2, `Proofgoal::autoprove`), for
a goal `G` whose negation has the kernel number `pk` and is no longer in the engine: the steps of
a `proofgoal` block refuting `¬G`, if
* one of `direct` (the additional premise, and for the goal `D|ω` the constraint `D`) strongly
  syntactically implies `G` (`implies`), or
* with the assignment `ρ` that the database propagates (the root trail of the engine), some live
  constraint `D` not in `skip` has `D|ρ` implying `G|ρ`. Then the block first derives the units
  of `ρ` on the variables of `D` and `G` by a hinted `rup`. If `core`, `D` is a core constraint
  or numbered from `start`: VeriPB 3.0.2 adds the constraints of a core-only subproof to the core
  set (`ForwardsChecker::execute_rule`), `¬C` among them when the step has a subproof.

VeriPB tries every constraint of the database for the second case; only those containing a
literal of `G|ρ` can succeed, since with no conflict at the root no `D|ρ` is a contradiction, and
a constraint sharing no literal with `G|ρ` implies it only if `G|ρ` is trivial, when the goal is
RUP. So the constraints tried are those containing a variable of `G|ρ`, from `varOcc`, the
variables with fewer occurrences first. -/
private def implGoal (S : St) (start : ℕ) (core : Bool) (direct skip : List ℕ) (G : PBConstr)
    (pk : ℕ) : EM (Option (Array Step)) := do
  let t := keyOf G
  for i in direct do
    let e ← S.entry i
    if implies e.key t then
      if let some ops ← S.implRefute e G t pk none then return some #[.pol ops]
  let some tr ← S.engExtend [] | return none
  let ρ : Std.HashMap ℕ Bool := tr.foldl (fun m l => m.insert l.1 l.2) {}
  let st := substKey ρ t
  let db ← S.db.get
  let occ ← S.varOcc.get
  let tm : Std.HashMap (ℕ × Bool) ℕ :=
    st.terms.foldl (fun m x => m.insert (x.var, x.pos) x.coeff) {}
  -- The shortest occurrence lists first.
  let lists := (st.terms.map fun x => (occ[x.var]?).getD #[]).qsort (·.size < ·.size)
  let mut seen : Std.HashSet ℕ := {}
  for l in lists do
    for i in l do
      if seen.contains i then continue
      seen := seen.insert i
      let some e := db[i]? | continue
      if i == 0 || !e.alive || (core && !e.core && i < start) || skip.contains i then continue
      if !substImplies ρ tm e.key st then continue
      -- The units of `ρ` on the variables of `D` and `G`.
      let vs : Std.HashSet ℕ := (e.key.terms ++ t.terms).foldl (fun m t => m.insert t.var) {}
      let us := tr.filter (vs.contains ·.1)
      if us.isEmpty then
        let some ops ← S.implRefute e G st pk none | return none
        return some #[.pol ops]
      let U : PBConstr := ⟨us.toList.map ((1, ·)), us.size⟩
      let some h ← S.engRupHints (negateParsed U) | return none
      let u ← S.takeKid
      let some ops ← S.implRefute e G st pk (some (keyOfParsed U, u)) | return none
      return some #[.rup U h.toList, .pol ops]
  return none

/-- **Prove goals automatically** (§5.5.2): for each goal not proved by the user (`proved`), a
`proofgoal` block whose premises propagate to a conflict, closed by a hinted `rup` of `0 ≥ 1`, or,
for a goal that is a constraint of the database numbered below `start` (a core constraint if
`core`), the sum of its negation and that constraint, or else a refutation by syntactic
implication (`implGoal`) from the additional premise `prem` or a database constraint other than
those of `skip` (a core constraint or one numbered from `start` if `core`). A goal none proves
fails the elaboration, as in VeriPB. The premises take kernel numbers but no augmented ones. -/
def autoGoals (S : St) (start : ℕ) (core : Bool) (proved : List GoalId) (gs : List Goal)
    (prem : Option ℕ := none) (skip : List ℕ := []) : EM (Array RedItem) := do
  let mut out := #[]
  for (g, ps, G?, src) in gs do
    if proved.contains g then continue
    let mark ← S.augNext
    let mut pk := 0
    for p in ps do
      pk ← S.takeKid
      let _ ← S.add p pk false false
    match ← S.rupContra with
    | some h =>
      let k ← S.takeKid
      out := out.push (.goal g [.rup ⟨[], 1⟩ h] k)
    | none =>
      let some G := G? | S.fail s!"a proof goal could not be autoproven ({repr g})"
      match ← S.findBelow start core G with
      | some i =>
        let e ← S.entry i
        let k ← S.takeKid
        out := out.push (.goal g [.pol [.id pk, .id e.kid, .add]] k)
      | none =>
        -- The substituted assignment is propagated without `¬G`.
        S.popTo mark
        let some sub ← S.implGoal start core (prem.toList ++ src.toList) skip G pk
          | S.fail s!"a proof goal could not be autoproven ({repr g})"
        let k ← S.takeKid
        out := out.push (.goal g sub.toList k)
    S.popTo mark
  return out

/-- The live constraints numbered below `start` that contain a variable the witness sets (core
constraints if `core`, and other than `skip`). -/
private def touched (S : St) (start : ℕ) (core : Bool) (ω : Witness) (skip : ℕ := 0) :
    EM (Array ℕ) := do
  let occ ← S.varOcc.get
  let db ← S.db.get
  let mut seen : Std.HashMap ℕ Unit := {}
  let mut out := #[]
  for (x, _) in ω do
    for i in (occ[x]?).getD #[] do
      if i < start && i != skip && !seen.contains i && db[i]!.alive && (!core || db[i]!.core)
      then
        seen := seen.insert i ()
        out := out.push i
  return out.qsort (· < ·)

/-- The goals of a database constraint `D` under `ω` that are not covered: `D|ω`, unless `ω` sets
every literal of `D` it touches true, or `D` implies `D|ω`, or `D|ω` is covered. -/
private def dbGoals (S : St) (start : ℕ) (core : Bool) (negC : Option PBConstr) (ω : Witness)
    (ids : Array ℕ) : EM (List Goal) := do
  let db ← S.db.get
  let mut out := #[]
  for i in ids do
    let e := db[i]!
    let G := Witness.substC ω e.c
    if Witness.touchedTrue ω e.c || weakImplies e.c G then continue
    if ← S.covered start core true negC G then continue
    out := out.push (GoalId.db e.kid, [G.negate], some G, some i)
  return out.toList

/-- The goals of `red C : ω` that are not covered (§5.4.1, §5.5.1), with the database of the step
numbered below `start`: `#1` is `C|ω`, then the order goals (if the witness touches the loaded
order), the objective goal, and `D|ω` for the constraints `D` touched by `ω` (core constraints in
strengthening-to-core mode, `gsCore`). -/
def redGoals (S : St) (start : ℕ) (gsCore : Bool) (c : PBConstr) (ω : Witness)
    (skip : ℕ := 0) : EM (List Goal) := do
  let obj ← S.obj.get
  let ord ← S.order.get
  let negC := c.negate
  let hash := redHashGoals obj ord ω c
  let mut out : Array Goal := #[]
  let n := ((ord.map (·.leGoals ω)).getD []).length
  for (G, k) in hash.zipIdx do
    -- The order goals need no proof when the witness leaves the order alone.
    if 1 ≤ k && k ≤ n && ord.any (·.untouched ω) then continue
    if !(← S.covered start false false (some negC) G) then
      out := out.push (.hash (k + 1), [G.negate], some G, none)
  let ids ← S.touched start gsCore ω skip
  return out.toList ++ (← S.dbGoals start false (some negC) ω ids)

/-- The goals of `dom C : ω` that are not covered (§5.4.2): the order goals, goal `#N + 1` with the
constraints `O⪯(z, z↾ω, a)` to refute, the objective goal, and `D|ω` for the core constraints
`D` touched by `ω`. -/
def domGoals (S : St) (start : ℕ) (L : LoadedOrder) (c : PBConstr) (ω : Witness) :
    EM (List Goal) := do
  let obj ← S.obj.get
  let negC := c.negate
  let le := L.leGoals ω
  let mut out : Array Goal := #[]
  for (G, k) in le.zipIdx do
    if !(← S.covered start false false (some negC) G) then
      out := out.push (.hash (k + 1), [G.negate], some G, none)
  out := out.push (.hash (le.length + 1), (L.geGoals ω).map normalize, none, none)
  if let some f := obj then
    let G := objGoal f ω
    if !(← S.covered start false false (some negC) G) then
      out := out.push (.hash (le.length + 2), [G.negate], some G, none)
  let ids ← S.touched start true ω
  return out.toList ++ (← S.dbGoals start false (some negC) ω ids)

/-- The labels of the goals proved by the items of a subproof. -/
def givenGoals : List RedItem → List GoalId
  | [] => []
  | .goal g _ _ :: items => g :: givenGoals items
  | .scope _ inner :: items => givenGoals inner ++ givenGoals items
  | .step _ :: items => givenGoals items

/-- Run `act` with a fresh propagation engine holding only the live core constraints (other than
`skip`) and the constraints numbered from `start`: the goals of `obju`, of the changes of the
preserved set and of checked deletion are derived from the core set alone (§5.9, §5.10,
§5.7.1), to which VeriPB 3.0.2 adds the constraints of the subproof. -/
def withCoreEngine {α : Type} (S : St) (start : ℕ) (skip : ℕ) (act : EM α) :
    EM α := do
  let mut eng := Engine.new
  let db ← S.db.get
  let mut db' := db
  for i in [1:db.size] do
    let e := db[i]!
    if e.alive && i != skip && (e.core || start ≤ i) then
      let (eng', k) := eng.add e.c (.id e.kid)
      eng := eng'
      db' := db'.set! i { e with eidx := k }
  let saved := db
  S.db.set db'
  -- The fresh engine replaces the main one while `act` runs.
  let main ← S.swapEng eng
  let r ← act
  let _ ← S.swapEng main
  -- Restore the engine indices of the main engine.
  let after ← S.db.get
  S.db.set (after.mapIdx fun i e => if h : i < saved.size then
    { e with eidx := saved[i].eidx } else e)
  return r

/-- Mark every live constraint as a core constraint. -/
def allCore (S : St) : EM Unit :=
  S.db.modify (·.map fun e => { e with core := true })

/-- A logged solution, extended by propagation and completed with the other variables of the
database false (§5.8.1). -/
def completeSolution (S : St) (ρ : List (Literal ℕ)) : EM (List (Literal ℕ)) := do
  let db ← S.db.get
  let cs := (db.filter (·.alive)).toList.map (·.c)
  if solves ρ cs then return ρ
  let some ext ← S.engExtend ρ | S.fail "sol: the solution propagates to a conflict"
  let mut seen : Std.HashMap ℕ Unit := {}
  for l in ext do seen := seen.insert l.1 ()
  let mut out := ext
  for c in cs do
    for t in c.terms do
      if !seen.contains (termVar t) then
        seen := seen.insert (termVar t) ()
        out := out.push (termVar t, false)
  return out.toList

end St

end Cslib.Logic.PL.VeriPB.Elab

end
