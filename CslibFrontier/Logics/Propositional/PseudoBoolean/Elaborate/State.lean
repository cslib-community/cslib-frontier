/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Key
public import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Propagate
public import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Syntax

/-!
# Elaborator state and database operations

Internal state structures (`Entry`, `Ext`, `EM`, `St`, `Field`) and database / deletion
operations for the VeriPB elaborator (`Cslib.Logic.PL.VeriPB.Elab`). Publicly imported by
`Elaborate.Pol` and plain-imported by `Elaborate.Core`.
-/

public section

namespace Cslib.Logic.PL.VeriPB.Elab

open PBConstr

/-- A constraint of the elaborator's database. -/
structure Entry where
  /-- The constraint, as the kernel stores it. -/
  c : PBConstr
  /-- Its kernel number. -/
  kid : ℕ
  /-- Its engine index. -/
  eidx : ℕ
  /-- It is in the database. -/
  alive : Bool
  /-- It is a core constraint. -/
  core : Bool
  /-- Its canonical form. -/
  key : Key

instance : Inhabited Entry := ⟨⟨⟨[], 0⟩, 0, 0, false, false, ⟨#[], 0⟩⟩⟩

/-- The state of the elaborator: a value, updated in place while it is uniquely referenced. -/
structure Ext where
  /-- The state of the lexer. -/
  lex : LexState
  /-- The propagation engine. -/
  eng : Engine
  /-- The database, by augmented number; index `0` is unused. -/
  db : Array Entry
  /-- The next kernel number. -/
  kerNext : ℕ
  /-- The labels. -/
  labels : Std.HashMap String ℕ
  /-- For each canonical form, the live constraints with it and the kill counter of `del spec`
  (§5.7.3). -/
  specs : Std.HashMap Key (Array ℕ × ℕ)
  /-- The constraints tagged with each level (§5.7.2). -/
  levels : Std.HashMap ℤ (Array ℕ)
  /-- The current level. -/
  level : Option ℤ
  /-- The current objective. -/
  obj : Option Objective
  /-- The current preserved set. -/
  pres : Option (List ℕ)
  /-- The defined orders. -/
  orders : Std.HashMap String Order
  /-- The loaded order. -/
  order : Option LoadedOrder
  /-- Strengthening-to-core mode. -/
  tcb : Bool
  /-- The constraints containing each variable, live or not, for the goals of a witness. -/
  varOcc : Std.HashMap ℕ (Array ℕ)

/-- The elaborator monad. -/
abbrev EM := EStateM String Ext

/-- Run a step of the parser, on the state of the lexer taken out of the state, so that it is
updated in place. -/
@[inline] def liftPM {α : Type} (x : PM α) : EM α := fun
  | ⟨lex, eng, db, kerNext, labels, specs, levels, level, obj, pres, orders, order, tcb, varOcc⟩ =>
    match x lex with
    | .ok a lex =>
      .ok a ⟨lex, eng, db, kerNext, labels, specs, levels, level, obj, pres, orders, order, tcb,
        varOcc⟩
    | .error e lex =>
      .error e ⟨lex, eng, db, kerNext, labels, specs, levels, level, obj, pres, orders, order, tcb,
        varOcc⟩

instance : MonadLift PM EM := ⟨liftPM⟩

/-- The elaborator's handle on the proof text, whose state is that of `EM`. -/
structure St where
  /-- The lexer. -/
  L : Lexer

/-- A field of the elaborator's state. -/
structure Field (α : Type) where
  /-- Read the field. -/
  read : Ext → α
  /-- Write the field. -/
  write : α → Ext → Ext

namespace Field

variable {α : Type}

/-- The value of the field. -/
@[inline] def get (f : Field α) : EM α := fun e => .ok (f.read e) e

/-- Set the field. -/
@[inline] def set (f : Field α) (a : α) : EM Unit := fun e => .ok () (f.write a e)

/-- Change the field. -/
@[inline] def modify (f : Field α) (g : α → α) : EM Unit :=
  fun e => .ok () (f.write (g (f.read e)) e)

end Field

namespace St

/-- The field `db` of the state. -/
@[inline] def db (_ : St) : Field (Array Entry) := ⟨(·.db), fun a e => { e with db := a }⟩

/-- The field `kerNext` of the state. -/
@[inline] def kerNext (_ : St) : Field (ℕ) :=
    ⟨(·.kerNext), fun a e => { e with kerNext := a }⟩

/-- The field `labels` of the state. -/
@[inline] def labels (_ : St) : Field (Std.HashMap String ℕ) :=
    ⟨(·.labels), fun a e => { e with labels := a }⟩

/-- The field `specs` of the state. -/
@[inline] def specs (_ : St) : Field (Std.HashMap Key (Array ℕ × ℕ)) :=
    ⟨(·.specs), fun a e => { e with specs := a }⟩

/-- The field `levels` of the state. -/
@[inline] def levels (_ : St) : Field (Std.HashMap ℤ (Array ℕ)) :=
    ⟨(·.levels), fun a e => { e with levels := a }⟩

/-- The field `level` of the state. -/
@[inline] def level (_ : St) : Field (Option ℤ) :=
    ⟨(·.level), fun a e => { e with level := a }⟩

/-- The field `obj` of the state. -/
@[inline] def obj (_ : St) : Field (Option Objective) :=
    ⟨(·.obj), fun a e => { e with obj := a }⟩

/-- The field `pres` of the state. -/
@[inline] def pres (_ : St) : Field (Option (List ℕ)) :=
    ⟨(·.pres), fun a e => { e with pres := a }⟩

/-- The field `orders` of the state. -/
@[inline] def orders (_ : St) : Field (Std.HashMap String Order) :=
    ⟨(·.orders), fun a e => { e with orders := a }⟩

/-- The field `order` of the state. -/
@[inline] def order (_ : St) : Field (Option LoadedOrder) :=
    ⟨(·.order), fun a e => { e with order := a }⟩

/-- The field `tcb` of the state. -/
@[inline] def tcb (_ : St) : Field (Bool) := ⟨(·.tcb), fun a e => { e with tcb := a }⟩

/-- The field `varOcc` of the state. -/
@[inline] def varOcc (_ : St) : Field (Std.HashMap ℕ (Array ℕ)) :=
    ⟨(·.varOcc), fun a e => { e with varOcc := a }⟩

/-- Apply `f` to the propagation engine, taken out of the state, so that it is updated in place. -/
@[inline] private def withEng {α : Type} (_ : St) (f : Engine → Engine × α) : EM α := fun
  | ⟨lex, eng, db, kerNext, labels, specs, levels, level, obj, pres, orders, order, tcb, varOcc⟩ =>
    let (eng, a) := f eng
    .ok a ⟨lex, eng, db, kerNext, labels, specs, levels, level, obj, pres, orders, order, tcb,
      varOcc⟩

/-- Add a constraint to the engine (`Cslib.Logic.PL.VeriPB.Elab.Engine.add`). -/
@[inline] private def engAdd (S : St) (c : PBConstr) (h : Hint) : EM ℕ :=
  S.withEng (·.add c h)

/-- Delete a constraint from the engine (`Cslib.Logic.PL.VeriPB.Elab.Engine.kill`). -/
@[inline] private def engKill (S : St) (i : ℕ) : EM Unit := S.withEng fun e => (e.kill i, ())

/-- The hints of `rup` from the engine (`Cslib.Logic.PL.VeriPB.Elab.Engine.rupHints`). -/
@[inline] def engRupHints (S : St) (neg : PBConstr) : EM (Option (Array Hint)) :=
  S.withEng (·.rupHints neg)

/-- Extend an assignment by the engine (`Cslib.Logic.PL.VeriPB.Elab.Engine.extend`). -/
@[inline] def engExtend (S : St) (ls : List (Literal ℕ)) :
    EM (Option (Array (Literal ℕ))) :=
  S.withEng (·.extend ls)

/-- Put the engine `e` in the state, and return the one it replaces. -/
@[inline] def swapEng (S : St) (e : Engine) : EM Engine := S.withEng fun e' => (e, e')

/-- Fail with a message naming the current line. -/
def fail {α : Type} (S : St) (msg : String) : EM α := liftPM (Parse.fail S.L msg)

/-- Take the next kernel number. -/
def takeKid (S : St) : EM ℕ := do
  let k ← S.kerNext.get
  S.kerNext.set (k + 1)
  return k

/-- The next augmented number. -/
def augNext (S : St) : EM ℕ := return (← S.db.get).size

/-- Add a constraint, stored by the kernel as `c` under the kernel number `kid`: it takes the
next augmented number, which is returned. `top` tags it with the current level. Its canonical
form `key` is computed unless given. -/
def add (S : St) (c : PBConstr) (kid : ℕ) (core top : Bool) (key? : Option Key := none) :
    EM ℕ := do
  let id ← S.augNext
  let eidx ← S.engAdd c (.id kid)
  let key := key?.getD (keyOf c)
  S.db.modify (·.push ⟨c, kid, eidx, true, core, key⟩)
  S.varOcc.modify fun m => c.terms.foldl (fun m t => m.alter (termVar t) fun
    | some ids => some (ids.push id)
    | none => some #[id]) m
  S.specs.modify fun m => m.alter key fun
    | some (ids, k) => some (ids.push id, k)
    | none => some (#[id], 0)
  if top then
    if let some l ← S.level.get then
      S.levels.modify fun m => m.alter l fun
        | some ids => some (ids.push id)
        | none => some #[id]
  return id

/-- The live entry with augmented number `id`. -/
def entry (S : St) (id : ℕ) : EM Entry := do
  let db ← S.db.get
  match db[id]? with
  | some e => if e.alive && id != 0 then return e else S.fail s!"constraint {id} is deleted"
  | none => S.fail s!"no constraint {id}"

/-- The augmented number a reference names. -/
def resolve (S : St) : Ref → EM ℕ
  | .abs n => return n
  | .rel k => do
    let n ← S.augNext
    if k ≤ n then return n - k else S.fail s!"bad relative reference -{k}"
  | .label l => do
    match (← S.labels.get)[l]? with
    | some n => return n
    | none => S.fail s!"unknown label {l}"

/-- The live entry a reference names. -/
def entryOf (S : St) (r : Ref) : EM Entry := do S.entry (← S.resolve r)

/-- Remove the constraint `id` from the database, the engine and the canonical index. -/
def drop (S : St) (id : ℕ) : EM Unit := do
  let e := (← S.db.get)[id]!
  if !e.alive then return
  S.engKill e.eidx
  S.db.modify (·.modify id ({ · with alive := false }))
  S.specs.modify fun m => m.alter e.key fun
    | some (ids, k) => some (ids.filter (· != id), k)
    | none => none

/-- Remove the constraints numbered from `start`, the local constraints of a subproof. -/
def dropFrom (S : St) (start : ℕ) : EM Unit := do
  let n ← S.augNext
  for i in [start:n] do S.drop i

/-- A live constraint numbered below `start` equal to `G` up to the order of terms (a core
constraint if `core`). -/
def findBelow (S : St) (start : ℕ) (core : Bool) (G : PBConstr) : EM (Option ℕ) := do
  let db ← S.db.get
  match (← S.specs.get)[keyOf G]? with
  | some (l, _) => return l.find? fun i => i < start && (!core || db[i]!.core)
  | none => return none

/-- Remove the constraints numbered from `start` and give their numbers back: the premises of a
goal proved automatically, which take no number in the augmented proof (§5.5). -/
def popTo (S : St) (start : ℕ) : EM Unit := do
  S.dropFrom start
  S.db.modify (·.shrink start)

/-- The most recent live contradiction numbered from `start`, if any. -/
def lastContra (S : St) (start : ℕ) : EM (Option ℕ) := do
  let db ← S.db.get
  for k in [0:db.size - start] do
    let i := db.size - 1 - k
    let e := db[i]!
    if e.alive && decide e.c.IsContradiction then return some i
  return none

/-- The hinted `rup` of the contradiction `0 ≥ 1`, if propagation finds it. -/
def rupContra (S : St) : EM (Option (List Hint)) := do
  let c : PBConstr := ⟨[], 1⟩
  return (← S.engRupHints c.negate).map (·.toList)

/-- The kernel deletions of the augmented numbers `ids`, all live: `deld` of the derived ones
and the unchecked `delc` of the core ones (§5.7.1). -/
private def kernelDeletions (S : St) (ids : Array ℕ) : EM (Array TopStep) := do
  for i in ids do S.drop i
  -- Read after the deletions, which keep the kernel numbers and types: a copy of the database
  -- held across them would be copied by each.
  let db ← S.db.get
  let ds := ids.filter (!db[·]!.core) |>.map (db[·]!.kid)
  let cs := ids.filter (db[·]!.core) |>.map (db[·]!.kid)
  return (if ds.isEmpty then #[] else #[.deld ds.toList]) ++
    (if cs.isEmpty then #[] else #[.delc cs.toList])

/-- **Deletion by reference** of the augmented numbers `ids` (§5.7.2, §5.7.3): each is taken off
its canonical form; a form whose kill counter then reaches the number of its copies loses all of
them. -/
def deleteRefs (S : St) (ids : List ℕ) : EM (Array TopStep) := do
  let mut out : Array ℕ := #[]
  let mut keys : Array Key := #[]
  for i in ids do
    let e ← S.entry i
    if out.contains i then S.fail s!"constraint {i} deleted twice"
    out := out.push i
    keys := keys.push e.key
    S.specs.modify fun m => m.alter e.key fun
      | some (l, k) => some (l.filter (· != i), k)
      | none => none
  for key in keys do
    match (← S.specs.get)[key]? with
    | some (l, k) =>
      if 0 < k && l.size ≤ k then
        out := out ++ l.filter (!out.contains ·)
        S.specs.modify (·.insert key (#[], 0))
    | none => pure ()
  S.kernelDeletions out

/-- **Deletion by specification** of `c` (§5.7.2, §5.7.3). -/
def deleteSpec (S : St) (c : PBConstr) : EM (Array TopStep) := do
  let key := keyOfParsed c
  match (← S.specs.get)[key]? with
  | some (l, k) =>
    if l.isEmpty then S.fail "del spec: no such constraint"
    if l.size ≤ k + 1 then
      S.specs.modify (·.insert key (#[], 0))
      S.kernelDeletions l
    else
      S.specs.modify (·.insert key (l, k + 1))
      return #[]
  | none => S.fail "del spec: no such constraint"

end St

end Cslib.Logic.PL.VeriPB.Elab

end
