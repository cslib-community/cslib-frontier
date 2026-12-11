/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Key
public import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Syntax
public import CslibFrontier.Logics.Propositional.PseudoBoolean.Print
import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Auto
import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Pol
import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Propagate
import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.State
import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Trim

/-!
# An elaborator from the augmented to the kernel VeriPB format

`Cslib.Logic.PL.VeriPB.Elab.elaborate` reads a proof in the augmented format of VeriPB
[Bogaerts, Gocht, McCreesh and Nordström][BogaertsGochtMcCreeshNordstrom2023], version 3.0
(`Cslib.Logic.PL.VeriPB.Elab.AStep`), and produces a kernel proof
(`Cslib.Logic.PL.VeriPB.RedProof`) for the checker `Cslib.Logic.PL.VeriPB.checkRed`, as the
elaborator of the VeriPB tool does (`veripb --elaborate`, version 3.0.2, crate `veripb-rules`,
module `elaboration`). It is untrusted: its output is checked by the kernel checker. Of its
parts, the propagation engine is proved sound
(`Cslib.Logic.PL.VeriPB.Elab.Engine.Built.rupHints_sound`), and its operations on canonical forms
are proved to agree with the kernel's rules, in
`CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Canonical`; that it is faithful to the
augmented proof is not proved yet (#8782). It keeps its own database, with the number each
constraint has in the augmented proof and the number it gets in the kernel proof, which differ
once a rule elaborates into several kernel steps; references are translated through it. Section
numbers below are those of the VeriPB/CakePB documentation, 22 June 2026 edition.

**Elaboration of the augmented rules.**
* `pol` (§5.2.1). The kernel operations are kept. `k -` lowers the degree by adding `k x` and
  `k ¬x` for a variable `x` not in the constraint. `k c` (division in variable form) first adds
  `(a mod k) x` for each term `a ¬x`, which makes the coefficients of negative literals multiples
  of `k`, and then divides in normalized form. A mixed-integer-rounding cut `k n` or `k m`
  becomes a `pbc` step for the cut `M`, whose subproof adds the constraint, weakened up to
  multiples of `k` on the terms whose remainder is at least that `r` of the degree, to `¬M`,
  divides by `k - r`, and adds `r` times the result to `¬M`, a contradiction.
* `rup` without hints (§5.2.1): the hints come from the propagation engine
  (`Cslib.Logic.PL.VeriPB.Elab.Engine.rupHints`); with hints, read as a set, they are propagated
  to a fixpoint and replayed as an ordered list.
* `i` and `ia` (§5.2.2): strong syntactic implication, as VeriPB 3.0.2 checks it; `ia` becomes a
  `pol` step that weakens the premise, lowers its degree, saturates and adds literal axioms.
  `i` adds nothing.
* `del id`, `del spec`, `del range`, `setlvl` and `wiplvl` (§5.7.2, §5.7.3): the multiset
  semantics with kill counters of §5.7.3, each deletion becoming `deld` or the unchecked `delc`
  by the type of the constraint. `core range` (§5.1) becomes `core id`.
* The debugging rules `e`, `eobj` and `is_deleted` (§5.11) are checked here and dropped;
  `eord_def`, `eord_loaded` and `epreserved` are kernel rules and are kept. `ea C : j`, VeriPB 2's
  `e` that adds the constraint found, becomes the `pol` step `j`, a copy of it.
* Relative references and labels (§5) are resolved, the labels of the instance included, and
  those inside `def_order` local to its specification, transitivity proof and reflexivity proof,
  as in VeriPB 3.0.2; `pbc`, `proofgoal` and `UNSAT` without a closing constraint get the most
  recent contradiction in scope, and a `proofgoal` without one a hinted `rup` of the
  contradiction `0 ≥ 1` if propagation finds it.
* A logged solution is extended by propagation and completed with the remaining variables of the
  database false (§5.8).

The other rules are kernel rules; their subproofs are elaborated in turn. The goals of `red`,
`dom`, a checked deletion, `obju` and the changes of the preserved set that the kernel format does
not autoprove (§5.5.1) but the augmented format does (§5.5.2) get `proofgoal` blocks closed by a
hinted `rup`, or by the sum of the negated goal and a constraint of the database equal to it, or
by syntactic implication, as in VeriPB 3.0.2: from the additional premise, from `D` for the goal
`D|ω`, or from a constraint of the database once the assignment that the database propagates is
substituted into it and into the goal, the block then deriving that assignment by a hinted
`rup`. The goals that must be derived from the core set alone (§5.7.1, §5.9, §5.10) use a
propagation engine holding only the core set. Every `red`, `dom`, checked deletion, `obju` and
change of the preserved set gets a subproof, possibly empty, as CakePB's parser requires.

**Trimming.** As VeriPB's elaborator does, the kernel proof keeps only the top-level `pol` and
`rup` steps that the rest of the proof uses (by a private pass, `trim`), except when
the core set is compared with a formula (an output section) or receives every constraint
(`strengthening_to_core on`, `load_order`). Constraints are computed in canonical form in linear
time (`Cslib.Logic.PL.VeriPB.Elab.fadd`, …), with the results of the kernel's rules up to the
order of terms.

**Totality.** Every function of the elaborator, its parser and its propagation engine is total,
by structural or well-founded recursion, some loops taking fuel:
* the loops over the proof text, `St.topSteps` (private) and those of the parser, take
  `Cslib.Logic.PL.VeriPB.Elab.Parse.fuelOf`, one more than the number of bytes of the text, as
  each of their rounds reads a token; out of fuel, the elaborator fails with
  `internal error: out of fuel`;
* the loops over the trail of the engine take one more than the number of literal codes or the
  length of the trail, as each of their rounds processes a trail entry; out of fuel, they stop
  with the remaining entries unprocessed, so the engine may miss a conflict or a propagated
  literal, and a hintless `rup` that needs it fails;
* the propagation of the hints of a hinted `rup` takes one more than the number of their terms,
  as each round but the last assigns at least one more literal; out of fuel, the `rup` fails.

That the fuel suffices is not proved: it is part of the completeness that remains open (#8782).
The state of the elaborator, that of the lexer and of the propagation engine included, is a value
threaded through a state monad and updated in place while it is uniquely referenced, not a
mutable reference in `ST`, whose operations are opaque to proofs. So
`Cslib.Logic.PL.VeriPB.Elab.elaborate` is a function with equations, as proofs of its
faithfulness and completeness against the declarative semantics of the augmented format
(`Cslib.Logic.PL.VeriPB.Elab.AugValid`, for the clausal and `pol` fragment) need; both remain
open (#8782).

**Not elaborated**: `rup` without hints inside `def_order` (the kernel checker accepts it, as
`Cslib.Logic.PL.VeriPB.Step.rupSearch`; CakePB does not), solutions with shrunk variables
(`solx *x`), the unchecked assertion `a`, reified constraints in proofs, and output sections
given as a file.

## References

* [B. Bogaerts, S. Gocht, C. McCreesh, J. Nordström, *Certified Dominance and Symmetry Breaking for
  Combinatorial Optimisation*][BogaertsGochtMcCreeshNordstrom2023]
-/

public section

namespace Cslib.Logic.PL.VeriPB.Elab

open PBConstr

namespace St

/-! ### Steps -/

/-- The value a label gets from a rule that derives nothing: its premise or match. -/
private abbrev Returned := Option ℕ

/-- The closing contradiction of a subproof whose constraints are numbered from `start`: the
given one, or the most recent contradiction, or else a hinted `rup` of `0 ≥ 1` found by
propagation, or, for a subproof refuting `¬G` (`goal`, with the kernel number of `¬G`), a `pol`
step adding `¬G` to `G` derived from a constraint of the database that implies it. The extra step
is returned, to append. -/
private def closing (S : St) (start : ℕ) (q : Option Ref) (goal : Option (ℕ × PBConstr)) :
    EM (Array Step × ℕ) := do
  match q with
  | some r => return (#[], (← S.entryOf r).kid)
  | none =>
    match ← S.lastContra start with
    | some i => return (#[], (← S.entry i).kid)
    | none =>
      match ← S.rupContra with
      | some h =>
        let k ← S.takeKid
        return (#[.rup ⟨[], 1⟩ h], k)
      | none =>
        let some (n, G) := goal | S.fail "subproof: no contradiction"
        let t := keyOf G
        let i ← try S.implPremise t none catch _ => S.fail "subproof: no contradiction"
        let e ← S.entry i
        let v := impOps ⟨e.key, #[.id e.kid]⟩ t (← S.lowerVar (e.c.terms ++ G.terms))
        if !(fadd v.k (keyOf G.negate)).isContradiction then S.fail "subproof: no contradiction"
        let k ← S.takeKid
        return (#[.pol (v.ops.push (.id n) |>.push .add).toList], k)

mutual

/-- **Elaborate an implicational step**, in a subproof or at top level: the kernel steps, and
the augmented number of the constraint the step names, for a label. -/
private def step (S : St) (top : Bool) (s : AStep) : EM (Array Step × Returned) := do
  match s with
  | .labeled l s =>
    let (ks, r) ← S.step top s
    let some id := r | S.fail s!"nothing to label with {l}"
    S.labels.modify (·.insert l id)
    return (ks, r)
  | .pol ops =>
    let (v, pre) ← S.polOps ops
    let k ← S.takeKid
    let id ← S.add v.c k false top v.k
    return (pre.push (.pol v.ops.toList), some id)
  | .rup c hs =>
    let h ← S.rupHintsOf c hs
    let k ← S.takeKid
    let id ← S.add (normalizeParsed c) k false top (keyOfParsed c)
    return (#[.rup c h], some id)
  | .imp c add hint =>
    let t := keyOfParsed c
    let i ← S.implPremise t hint
    if !add then return (#[], some i)
    let e ← S.entry i
    let v := impOps ⟨e.key, #[.id e.kid]⟩ t (← S.lowerVar (e.c.terms ++ c.terms))
    if v.k != t then S.fail "internal error: ia derivation"
    let k ← S.takeKid
    let id ← S.add v.c k false top v.k
    return (#[.pol v.ops.toList], some id)
  | .equal c hint => return (#[], some (← S.equalPremise (keyOfParsed c) hint))
  | .equalAdd c hint =>
    let e ← S.entry (← S.equalPremise (keyOfParsed c) hint)
    let k ← S.takeKid
    let id ← S.add e.c k false top e.key
    return (#[.pol [.id e.kid]], some id)
  | .isDeleted c =>
    match (← S.specs.get)[keyOfParsed c]? with
    | some (l, _) => if l.isEmpty then return (#[], none) else S.fail "is_deleted: not deleted"
    | none => return (#[], none)
  | .pbc c sub q =>
    let n ← S.takeKid
    let start ← S.augNext
    let _ ← S.add (negateParsed c) n false false
    let ks ← match sub with
      | some sub => S.steps false sub
      | none => pure #[]
    let (extra, qk) ← S.closing start q (some (n, c))
    -- Without a subproof, `¬C` takes no number, as in VeriPB (the kernel step has a subproof).
    if sub.isNone then S.popTo start else S.dropFrom start
    let k ← S.takeKid
    let id ← S.add (normalizeParsed c) k false top
    return (#[.pbc c (ks ++ extra).toList qk], some id)
  | .noop => return (#[], none)
  | _ => S.fail "this rule is allowed only at top level"

/-- Elaborate implicational steps, after the kernel steps `out`. -/
private def steps (S : St) (top : Bool) : List AStep → (out : Array Step := #[]) →
    EM (Array Step)
  | [], out => return out
  | s :: ss, out => do S.steps top ss (out ++ (← S.step top s).1)

end

/-- The premises of the goals and scopes of a subproof: for a goal label, its kernel label and
the constraints it adds; for a scope, its constraints. -/
private structure Premises where
  /-- The premises of a goal. -/
  goal : AGoal → EM (GoalId × List PBConstr)
  /-- The premises of a scope. -/
  scope : Bool → Option (List PBConstr)

/-- **Elaborate the items of a subproof** of `red`, `dom`, a checked deletion, `obju` or a change
of the preserved set. A `proofgoal` block without a closing contradiction gets the most recent
one, or a hinted `rup` of `0 ≥ 1`. -/
private def items (S : St) (P : Premises) :
    List AStep → (out : Array RedItem := #[]) → EM (Array RedItem)
  | [], out => return out
  | .goal g sub q :: ss, out => do
    let (kg, ps) ← P.goal g
    let start ← S.augNext
    for p in ps do
      let k ← S.takeKid
      let _ ← S.add p k false false
    let ks ← S.steps false sub
    let (extra, qk) ← S.closing start q none
    let ks := ks ++ extra
    S.dropFrom start
    S.items P ss (out.push (.goal kg ks.toList qk))
  | .scope b inner :: ss, out => do
    let some ps := P.scope b | S.fail "scope not allowed here"
    let start ← S.augNext
    for p in ps do
      let k ← S.takeKid
      let _ ← S.add p k false false
    let ki ← S.items P inner
    S.dropFrom start
    S.items P ss (out.push (.scope b ki.toList))
  | s :: ss, out => do S.items P ss (out ++ (← S.step false s).1.map .step)

/-- The `#k` entry of a list of goals, numbered from `1`. -/
private def hashAt {α : Type} (l : List α) (k : ℕ) : Option α := if k = 0 then none else l[k - 1]?

/-- The premises of the subproof of `red C : ω` (`dom = false`) or `dom C : ω`, with the database
`db₀` of the step given by its augmented numbers. -/
private def redPremises (S : St) (dom : Bool) (c : PBConstr) (ω : Witness) :
    EM Premises := do
  let obj ← S.obj.get
  let ord ← S.order.get
  let db₀ ← S.db.get
  let dbGoal (r : Ref) : EM (GoalId × List PBConstr) := do
    let i ← S.resolve r
    let some e := db₀[i]? | S.fail s!"proofgoal: no constraint {i}"
    if !e.alive || (dom && !e.core) then S.fail s!"proofgoal: constraint {i} is not a goal"
    return (.db e.kid, [(Witness.substC ω e.c).negate])
  if dom then
    let some L := ord | S.fail "dom: no order loaded"
    return ⟨fun
      | .hash k => match hashAt (domHashPremises obj L ω) k with
        | some ps => pure (.hash k, ps)
        | none => S.fail s!"proofgoal: no goal #{k}"
      | .ref r => dbGoal r, domScope L ω⟩
  return ⟨fun
    | .hash k => match hashAt (redHashGoals obj ord ω c) k with
      | some G => pure (.hash k, [G.negate])
      | none => S.fail s!"proofgoal: no goal #{k}"
    | .ref r => dbGoal r, redScope ord ω⟩

/-- The premises of a subproof whose goals are only `#k`, the constraints `gs`. -/
private def hashPremises (S : St) (gs : List PBConstr) : Premises :=
  ⟨fun
    | .hash k => match hashAt gs k with
      | some G => pure (.hash k, [G.negate])
      | none => S.fail s!"proofgoal: no goal #{k}"
    | .ref _ => S.fail "proofgoal: no database goals here", fun _ => none⟩

/-- **Elaborate a top-level rule**. -/
private def top (S : St) (s : AStep) : EM (Array TopStep) := do
  match s with
  | .labeled l s' =>
    match s' with
    | .red .. | .sol .. | .obji .. | .pol .. =>
      let n ← S.augNext
      let ks ← S.top s'
      if (← S.augNext) == n then S.fail s!"nothing to label with {l}"
      S.labels.modify (·.insert l ((← S.augNext) - 1))
      return ks
    | _ =>
      let (ks, _) ← S.step true s
      return ks.map .step
  | .red dom c ω sub q =>
    let P ← S.redPremises dom c ω
    let core ← S.tcb.get
    let ord ← S.order.get
    let n ← S.takeKid
    let start ← S.augNext
    let _ ← S.add (negateParsed c) n false false
    let ki ← match sub with
      | some sub => S.items P sub
      | none => pure #[]
    let qk ← q.mapM fun r => do return (← S.entryOf r).kid
    -- The goals the user left to autoproving.
    let auto ← if qk.isSome then pure #[] else do
      let gs ← if dom then
          match ord with
          | some L => S.domGoals start L c ω
          | none => S.fail "dom: no order loaded"
        else S.redGoals start core c ω
      S.autoGoals start false (givenGoals ki.toList) gs (prem := some start)
        (skip := if sub.isNone then [start] else [])
    let ki := ki ++ auto
    -- The kernel step always has a subproof, as CakePB's parser requires; without one in the
    -- augmented proof, `¬C` takes no augmented number.
    if sub.isNone then S.popTo start else S.dropFrom start
    let k ← S.takeKid
    let _ ← S.add (normalizeParsed c) k core true
    return #[if dom then .dom c ω (some ki.toList) qk else .red c ω (some ki.toList) qk]
  | .delId ids => S.deleteRefs (← ids.mapM S.resolve)
  | .delSpec c => S.deleteSpec c
  | .delRange a b =>
    let a ← S.resolve a
    let b ← S.resolve b
    let db ← S.db.get
    S.deleteRefs ((List.range' a (b - a)).filter fun i => (db[i]?.map (·.alive)).getD false)
  | .deld ids =>
    let ids ← ids.mapM S.resolve
    for i in ids do
      if (← S.entry i).core then S.fail s!"deld: constraint {i} is a core constraint"
    S.deleteRefs ids
  | .delc ids =>
    let ids ← ids.mapM S.resolve
    for i in ids do
      if !(← S.entry i).core then S.fail s!"delc: constraint {i} is a derived constraint"
    S.deleteRefs ids
  | .delcChecked r ω sub q =>
    let i ← S.resolve r
    let e ← S.entry i
    let obj ← S.obj.get
    let ord ← S.order.get
    if !e.core then
      -- A derived constraint needs no check.
      return ← S.deleteRefs [i]
    let n ← S.takeKid
    let start ← S.augNext
    let _ ← S.add e.c.negate n false false
    let P : Premises := ⟨fun
      | .hash k => match hashAt (redHashGoals obj ord ω e.c) k with
        | some G => pure (.hash k, [G.negate])
        | none => S.fail s!"proofgoal: no goal #{k}"
      | .ref r => do
        let d ← S.entryOf r
        return (.db d.kid, [(Witness.substC ω d.c).negate]), redScope ord ω⟩
    let ki ← match sub with
      | some sub => S.items P sub
      | none => pure #[]
    let qk ← q.mapM fun r => do return (← S.entryOf r).kid
    let auto ← if qk.isSome then pure #[] else
      S.withCoreEngine start i do
        let gs ← S.redGoals start true e.c ω (skip := i)
        S.autoGoals start true (givenGoals ki.toList) gs (prem := some start)
          (skip := i :: if sub.isNone then [start] else [])
    let ki := ki ++ auto
    if sub.isNone then S.popTo start else S.dropFrom start
    S.drop i
    return #[.delcChecked e.kid ω (some ki.toList) qk]
  | .coreId ids =>
    let ids ← ids.mapM S.resolve
    let es ← ids.mapM S.entry
    for i in ids do S.db.modify (·.modify i ({ · with core := true }))
    return #[.core (es.map (·.kid))]
  | .coreRange a b =>
    let a ← S.resolve a
    let b ← S.resolve b
    let db ← S.db.get
    let ids := (List.range' a (b - a)).filter fun i => (db[i]?.map (·.alive)).getD false
    for i in ids do S.db.modify (·.modify i ({ · with core := true }))
    return if ids.isEmpty then #[] else #[.core (ids.map (db[·]!.kid))]
  | .setlvl l =>
    S.level.set (some l)
    return #[]
  | .wiplvl l =>
    let lv ← S.levels.get
    let ks := lv.fold (fun acc k _ => if l ≤ k then acc.push k else acc) #[]
    let db ← S.db.get
    let mut ids : Array ℕ := #[]
    for k in ks do
      for i in lv[k]! do
        if db[i]!.alive && !ids.contains i then ids := ids.push i
      S.levels.modify (·.erase k)
    S.deleteRefs ids.toList
  | .sol kind ρ =>
    let ρ ← S.completeSolution ρ
    match kind with
    | 0 => return #[.sol ρ]
    | 1 =>
      let some f ← S.obj.get | S.fail "soli: no objective"
      let k ← S.takeKid
      let _ ← S.add (f.improving (f.eval (assignOf ρ))).normalize k true true
      return #[.soli ρ]
    | _ =>
      let some P ← S.pres.get | S.fail "solx: no preserved set"
      let k ← S.takeKid
      let _ ← S.add (exclusion P ρ) k true true
      return #[.solx ρ]
  | .obji v =>
    let some f ← S.obj.get | S.fail "obji: no objective"
    let k ← S.takeKid
    let _ ← S.add (f.improving v).normalize k true true
    return #[.obji v]
  | .obju diff g sub =>
    let some f ← S.obj.get | S.fail "obju: no objective"
    let f' := if diff then f.add g else g
    let gs := [f'.geGoal f, f.geGoal f']
    let start ← S.augNext
    let ki ← match sub with
      | some sub => S.items (S.hashPremises gs) sub
      | none => pure #[]
    let auto ← S.withCoreEngine start 0 do
      let mut need : Array Goal := #[]
      for (G, k) in gs.zipIdx do
        if !(← S.covered start true false none G) then
          need := need.push (GoalId.hash (k + 1), [G.negate], some G, none)
      S.autoGoals start true (givenGoals ki.toList) need.toList
    let ki := ki ++ auto
    S.obj.set (some f')
    return #[.obju diff g (some ki.toList)]
  | .stc on =>
    if on then S.allCore
    S.tcb.set on
    return #[.strengthenToCore on]
  | .defOrder name O sp w tp rp =>
    S.orders.modify (·.insert name O)
    return #[.defOrder name O sp w tp rp]
  | .loadOrder name z =>
    let some O := (← S.orders.get)[name]? | S.fail s!"unknown order {name}"
    S.allCore
    S.order.set (some ⟨O, z⟩)
    return #[.loadOrder name z]
  | .unloadOrder =>
    S.order.set none
    return #[.unloadOrder]
  | .eordDef name O => return #[.eordDef name O]
  | .eordLoaded name z => return #[.eordLoaded name z]
  | .presChange add x c sub =>
    let some P ← S.pres.get | S.fail "preserved set changes need a preserved set"
    let gs := presGoals x c
    let start ← S.augNext
    let ki ← match sub with
      | some sub => S.items (S.hashPremises gs) sub
      | none => pure #[]
    let auto ← S.withCoreEngine start 0 do
      let need : List Goal := (gs.zipIdx.filter fun (G, _) => G.normalize.degree != 0).map
        fun (G, k) => (GoalId.hash (k + 1), [G.negate], some G, none)
      S.autoGoals start true (givenGoals ki.toList) need
    let ki := ki ++ auto
    S.pres.set (some (if add then P.insert x else P.filter (· != x)))
    return #[.presChange add x c (some ki.toList)]
  | .epreserved vs => return #[.epreserved vs]
  | .eobj g =>
    match ← S.obj.get with
    | some f => if f.equiv g then return #[] else S.fail "eobj: not the current objective"
    | none => S.fail "eobj: no objective"
  | .pol .. =>
    -- At top level, the auxiliary constraints of a `pol` step are deleted after it: the `pol`
    -- steps before the last and the cuts of the `pbc` steps.
    let k₀ ← S.kerNext.get
    let (ks, _) ← S.step true s
    let mut k := k₀
    let mut tmp : Array ℕ := #[]
    for st in ks.pop do
      match st with
      | .pbc _ sub _ =>
        k := k + sub.length + 2
        tmp := tmp.push (k - 1)
      | _ =>
        tmp := tmp.push k
        k := k + 1
    return ks.map .step ++ (if tmp.isEmpty then #[] else #[.deld tmp.toList])
  | s => return (← S.step true s).1.map .step

/-- The kernel conclusion of an augmented one. -/
private def conclusion (S : St) : AConclusion → EM Conclusion
  | .unsat q => do
    match q with
    | some r => return .unsat (← S.entryOf r).kid
    | none =>
      match ← S.lastContra 1 with
      | some i => return .unsat (← S.entry i).kid
      | none => S.fail "conclusion UNSAT: no contradiction"
  | .sat asg => return .sat asg
  | .bounds lb q ub asg => do
    let kq ← match q with
      | some r => pure (← S.entryOf r).kid
      | none =>
        match ← S.lastContra 1 with
        | some i => pure (← S.entry i).kid
        | none =>
          let some f ← S.obj.get | S.fail "conclusion BOUNDS: no objective"
          let some l := lb | S.fail "conclusion BOUNDS INF: no contradiction"
          let t := keyOf (f.atLeast l)
          let db ← S.db.get
          match (db.toList.zipIdx.reverse.find? fun (e, i) =>
              i != 0 && e.alive && weakImplies e.c (f.atLeast l)) with
          | some (e, _) => pure e.kid
          | none => S.fail s!"conclusion BOUNDS: no constraint implies the bound {t.degree}"
    return .bounds lb kq ub asg
  | .noClaim => return .noClaim
  | .enumPartial n => return .enumPartial n
  | .enumComplete n q => do
    match q with
    | some r => return .enumComplete n (← S.entryOf r).kid
    | none =>
      match ← S.lastContra 1 with
      | some i => return .enumComplete n (← S.entry i).kid
      | none => S.fail "conclusion ENUMERATION_COMPLETE: no contradiction"

end St

/-- The result of elaboration: the kernel proof, its output section (`none` for `NONE`, else the
guarantee and `FILE` (`true`) or `IMPLICIT`), and the variable names. -/
structure Result where
  /-- The kernel proof. -/
  proof : RedProof
  /-- The output section. -/
  output : Option (Guarantee × Bool)
  /-- The variable names: those of the instance, extended by those of the proof
  (`Cslib.Logic.PL.VeriPB.Text.Names.Extends`). -/
  names : Text.Names

/-- Elaborate the top-level rules up to the output section, after the kernel steps `out` (each
with the kernel number of its constraint if it may be trimmed); whether no rule forbids
trimming (`trimmable`). At most `fuel` rules are read, which
`Cslib.Logic.PL.VeriPB.Elab.Parse.fuelOf` takes above the number of bytes. -/
private def St.topSteps (S : St) :
    ℕ → Array (TopStep × Option ℕ) → Bool → EM (Array (TopStep × Option ℕ) × Bool)
  | 0, _, _ => S.fail "internal error: out of fuel"
  | fuel + 1, out, trimmable => do
    match ← Parse.step (Parse.fuelOf S.L) S.L with
    | some s =>
      let k₀ ← S.kerNext.get
      let ts ← S.top s
      let k₁ ← S.kerNext.get
      -- A single `pol` or `rup` step deriving one constraint may be trimmed.
      let tag := match ts.toList with
        | [.step (.pol _)] | [.step (.rup ..)] => if k₁ == k₀ + 1 then some k₀ else none
        | _ => none
      let mut out := out
      let mut trimmable := trimmable
      for t in ts do
        match t with
        | .strengthenToCore _ | .loadOrder .. => trimmable := false
        | _ => pure ()
        -- Short runs of deletions of derived constraints become one, which the kernel checker
        -- runs as one pass over its database (its duplicate check is quadratic in the list).
        match out.back?, t with
        | some (.deld a, _), .deld b =>
          if a.length + b.length ≤ 32 then out := out.pop.push (.deld (a ++ b), none)
          else out := out.push (t, tag)
        | _, t => out := out.push (t, tag)
      S.topSteps fuel out trimmable
    | none => return (out, trimmable)

/-- Run the elaborator. -/
private def St.run (S : St) (F : List PBConstr) : EM Result := do
  let mut kid := 1
  for c in F do
    let _ ← S.add c.normalize kid true false
    kid := kid + 1
  let n ← Parse.header S.L
  if let some n := n then
    if n != F.length then S.fail s!"f {n}: the formula has {F.length} constraints"
  let (out, trimmable) ← S.topSteps (Parse.fuelOf S.L) #[] true
  let (sec, concl) ← Parse.tail S.L
  let c ← S.conclusion concl
  let next ← S.kerNext.get
  let names ← liftPM S.L.namesOf
  -- Release the database, the engine and the tables before trimming, which builds a second copy
  -- of the kernel proof.
  set (⟨Lexer.init ⟨[], 0⟩, Engine.new, #[], 0, {}, {}, {}, none, none, none, {}, none, false,
    {}⟩ : Ext)
  let (steps, c) := if trimmable && sec.isNone then trim out c next else (out.map (·.1), c)
  return ⟨⟨steps.toList, c⟩, sec, names⟩

/-- **The elaborator**: the kernel proof of the augmented proof text `pbp` for the formula `F`,
the objective `obj` and the preserved set `pres`, whose variables are named by `N` (for an OPB
text, `Cslib.Logic.PL.VeriPB.Text.opbNames`; by default the standard names,
`Cslib.Logic.PL.VeriPB.Text.stdNames`), or an error message. The proof may refer to the
constraint `k` of `F`, numbered from `1`, by a label `l` with `(l, k)` in `labels`, a later pair
taking precedence (the labels of an instance, `Cslib.Logic.PL.VeriPB.Text.parseOPBLabelled`).
Untrusted: the result is meant to be checked by `Cslib.Logic.PL.VeriPB.checkRed`. -/
def elaborate (F : List PBConstr) (obj : Option Objective) (pres : Option (List ℕ))
    (pbp : String) (N : Text.Names := Text.stdNames ⟨F, obj, pres⟩)
    (labels : List (String × ℕ) := []) : Except String Result :=
  -- The labels of the instance name its constraints, which keep their numbers `1, 2, …`.
  let e : Ext := ⟨Lexer.init N, Engine.new, #[default], F.length + 1, Std.HashMap.ofList labels, {},
    {}, none, obj, pres, {}, none, false, {}⟩
  match (St.run ⟨Lexer.new pbp N⟩ F).run e with
  | .ok r _ => .ok r
  | .error e _ => .error e

end Cslib.Logic.PL.VeriPB.Elab

end
