/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
-- upstream: local-only (project validation tooling)
import Lean

/-!
# Candidate parallel definitions and duplicate statements for `scripts/parallel_defs.py`

Run as `lake exe parallel_defs <lib-dir> <min-size> <max-shared>`, with one request per line on
standard input:

* `env M`: read module `M` from `<lib-dir>` as part of the environment;
* `lines M a-b,c-d`: read `M`, and examine its declarations whose code (from the line of the
  declared name to the end, so not the docstring) overlaps one of the 1-based line ranges;
  `lines M *` examines the whole module;
* `decl N`: examine the declaration `N`, wherever it is in the environment;
* `theorems`: compare the statements of theorems instead of the bodies of definitions (see
  "Duplicate statements" below);
* `both`: run both the definition comparison and the theorem-statement comparison;
* `external`: with `theorems` or `both`, also compare with the theorems of every module that the
  listed modules import, directly or not, and that is not listed itself: Lean core, Batteries,
  Mathlib, cslib and the other dependencies, found through `LEAN_PATH`;
* `save PATH`: instead of comparing, write an index of the listed modules and of every module they
  import to `PATH`;
* `index PATH`: take the modules that are not examined from this index, where it is current.

It reads the built `.olean` files (all three parts of a split module) without importing them. The
environment is every `def`, `abbrev`, `structure`, `class` and `inductive` of the listed modules,
private ones included; instances, structure projections, deprecated declarations and constants
that Lean generates are left out. The declarations examined through `lines` are its public ones.

Each module is reduced to a `Record` of sizes and 63-bit structural hashes, and the comparisons
below equate terms whose hashes agree. An index is a compacted region of these records. Its record
of a listed module is current while the module's source file, found relative to the working
directory, is unchanged. Its records of imported modules, and its choice of subterms of at least
`<min-size>` nodes, are not checked: the caller gives an index only to the reader, `<min-size>`,
toolchain and dependencies that it was written with.

The *body* of a definition is its value, and that of an inductive type is the list of its
constructors' types, with the type itself replaced by a placeholder. Bodies are anonymized: bound
and free variables, universe levels, binder names, the types of `fun` and `let` binders and
metadata are erased, so two bodies that differ in their carrier types, variable names or argument
order can still share large subterms.

For each examined declaration `a` and each other declaration `b` of the environment, the tool
finds the largest subterm, of at least `<min-size>` nodes counted as a tree, that both anonymized
bodies contain and that at most `<max-shared>` declarations of the environment contain in all, so
that common plumbing is ignored. It skips pairs where one body mentions the other or a constructor
or field of it (a wrapper or a specialization, which is how reuse looks) and pairs where one name
extends the other. It prints, by decreasing size, one JSON line per remaining pair:
`{"pair": size, "a": …, "am": module, "al": line, "b": …, "bm": …, "bl": …, "bp": b is private,
"bx": b is examined too, "as": size of a's body, "bs": size of b's body,
"c": [constants of the shared subterm]}`. Names are printed without their private prefix, and
lines are those of the declared names.

Before the pairs, it prints `{"alias": a, "am": …, "al": …, "b": …, "bm": …, "bl": …, "bp": …}` for
each examined definition whose body, after its leading `fun`s, is another declaration `b` of the
environment applied to bound variables only, such as `abbrev MCSPAt s := GapMCSP.yesSet s`: a
second name for an existing notion. The last line is
`{"examined": n, "modules": m, "missing": [requested modules without build outputs]}`.

## Duplicate statements

With `theorems`, the environment is every theorem of the listed modules, private ones included;
instances, deprecated theorems and the theorems that Lean generates (equation lemmas, `injEq`,
`induct`, …) are left out, and the theorems examined through `lines` include the private ones.
Two theorems state the same thing when their *statement keys* are equal. The key of a statement
(its type) is the type with

* binder names and kinds, universe levels (only whether a sort is `Prop` is kept) and metadata
  erased; bound variables keep their de Bruijn indices, so `∀ a b, a ≤ b` and `∀ a b, b ≤ a` stay
  apart;
* the binders of the leading `∀`s reordered (`canonicalBinders`): the premises, which nothing
  after them depends on, last, and each other instance-implicit binder as early as the binders it
  depends on allow, so that the order of hypotheses and of instance arguments does not matter;
* the notations `a ≥ b`, `a > b` and `a ≠ b` unfolded into `b ≤ a`, `b < a` and `¬ a = b`, as
  Lean defines them, the two sides of each `=` and `↔` put in a fixed order, and the default
  values of `optParam` and `autoParam` arguments dropped;
* built-in list lookup by a `Fin` index written as lookup by its natural-number value, ignoring
  only the bounds-proof argument of that lookup. Lists, indices and other arguments are kept;
  this does not unfold arbitrary definitions or identify custom indexing instances.

It prints one line per group of two or more theorems with the same key, at least one of them
examined, by decreasing size of the key: `{"group": size of the key (nodes counted as a tree),
"exact": whether the types are equal up to the first point alone, "thms": [{"n": name,
"m": module, "l": line, "p": private, "x": examined, "al": c or null}], "ext": [{"n": name,
"m": module}]}`. Here `al` is `c` when the proof is just the constant `c` applied to bound
variables (an alias), and `ext` lists at most five public theorems of the imported modules with
the same key. The last line is
`{"examined": n, "theorems": t, "modules": m, "external": e, "missing": […]}`, where `e` counts
the imported modules read.
-/
open Lean

namespace CslibFrontierScripts.ParallelDefs

/-- Last name components of the definitions that Lean generates for a declaration. -/
def generatedSuffixes : List String :=
  ["rec", "recOn", "casesOn", "brecOn", "binductionOn", "below", "ibelow", "noConfusion",
    "noConfusionType", "ctorIdx", "toCtorIdx", "ctorElim", "ctorElimType", "mk", "sizeOf_spec",
    "proxyType", "proxyTypeEquiv", "eq_def", "eq_unfold"]

/-- Whether a name, without its private prefix, is one Lean generates. -/
def isGenerated (n : Name) : Bool :=
  let n := privateToUserName n
  n.isInternalDetail || n.hasMacroScopes ||
    match n with
    | .str _ s => generatedSuffixes.contains s
    | _ => false

/-- Last name components of the theorems that Lean generates for a declaration, besides those
that `isGenerated` recognizes. -/
def generatedTheoremSuffixes : List String :=
  ["injEq", "inj", "induct", "induct_unfolding", "mutual_induct", "fun_cases",
    "fun_cases_unfolding", "congr_simp"]

/-- Whether a theorem name, without its private prefix, is one Lean generates. -/
def isGeneratedTheorem (n : Name) : Bool :=
  isGenerated n ||
    match privateToUserName n with
    | .str _ s => generatedTheoremSuffixes.contains s
    | _ => false

/-- Erase variables, universe levels, binder names, the types of `fun` and `let` binders and
metadata, keeping the sharing of `e`. Constants in `self` (an inductive type's own names) become
`_self`. -/
unsafe def anon (self : NameSet) (e : Expr) : StateM (Std.HashMap USize Expr) Expr := do
  let key := ptrAddrUnsafe e
  if let some r := (← get)[key]? then return r
  let r ← match e with
    | .bvar _ | .fvar _ | .mvar _ => pure (.bvar 0)
    | .sort _ => pure (.sort .zero)
    | .const n _ => pure (.const (if self.contains n then `_self else n) [])
    | .app f a => do pure (.app (← anon self f) (← anon self a))
    | .lam _ _ b _ => do pure (.lam `x (.bvar 0) (← anon self b) .default)
    | .forallE _ t b _ => do pure (.forallE `x (← anon self t) (← anon self b) .default)
    | .letE _ _ v b _ => do pure (.letE `x (.bvar 0) (← anon self v) (← anon self b) false)
    | .lit l => pure (.lit l)
    | .mdata _ b => anon self b
    | .proj s i b => do pure (.proj s i (← anon self b))
  modify (·.insert key r)
  return r

/-- A 63-bit structural hash: `Nat` stores it without allocating. Comparing hashes instead of
expressions is what lets an index stand in for the build outputs. The 32 bits of `Expr.hash` are
too few, since distinct subterms of a large library do collide. -/
abbrev Hash := Nat

/-- The structural hash and tree size of an expression whose binder names and kinds are already
erased. Each distinct pointer is visited once and passed to `onNode` with its hash and size. -/
unsafe def visit {σ : Type} (onNode : Expr → Hash → Nat → σ → σ) (e : Expr) :
    StateM (Std.HashMap USize (Hash × Nat) × σ) (Hash × Nat) := do
  let key := ptrAddrUnsafe e
  if let some r := (← get).1[key]? then return r
  let node (tag salt : UInt64) (children : List Expr) := do
    let mut h := mixHash tag salt
    let mut size := 1
    for c in children do
      let (h', n) ← visit onNode c
      h := mixHash h h'.toUInt64
      size := size + n
    pure ((h >>> 1).toNat, size)
  let (h, n) ← match e with
    | .bvar i => node 1 (hash i) []
    | .fvar f => node 2 (hash f.name) []
    | .mvar m => node 3 (hash m.name) []
    | .sort l => node 4 (hash l) []
    | .const c _ => node 5 (hash c) []
    | .app f a => node 6 0 [f, a]
    | .lam _ t b _ => node 7 0 [t, b]
    | .forallE _ t b _ => node 8 0 [t, b]
    | .letE _ t v b _ => node 9 0 [t, v, b]
    | .lit (.natVal k) => node 10 (hash (toString k)) []
    | .lit l => node 11 (hash l) []
    | .mdata _ b => node 12 0 [b]
    | .proj c i b => node 13 (mixHash (hash c) (hash i)) [b]
  modify fun (memo, acc) => (memo.insert key (h, n), onNode e h n acc)
  return (h, n)

/-- The structural hash and tree size of an erased expression. -/
unsafe def hashSize (e : Expr) : Hash × Nat :=
  (visit (fun _ _ _ u => u) e).run' ({}, ())

/-- The size of an anonymized body and its distinct subterms of at least `minSize` nodes. -/
unsafe def bigSubterms (minSize : Nat) (self : NameSet) (body : Expr) :
    Nat × Std.HashMap Hash (Nat × Expr) :=
  let (a, _) := (anon self body).run {}
  let ((_, n), (_, big)) := (visit (fun e h n big =>
    if n ≥ minSize then big.insert h (n, e) else big) a).run ({}, {})
  (n, big)

/-- The constant `c` when `e` is, after its leading `fun`s, `c` applied to bound variables. -/
partial def aliasTarget? : Expr → Option Name
  | .lam _ _ b _ => aliasTarget? b
  | .mdata _ b => aliasTarget? b
  | e => match e.getAppFn with
    | .const c _ => if e.getAppArgs.all (·.consumeMData.isBVar) then some c else none
    | _ => none

/-- What the comparison needs of a definition or inductive type: the constants its body uses, the
size of the anonymized body and the hashes of its large subterms. -/
structure DefRecord where
  name : Name
  line : Nat
  aliasOf : Option Name
  uses : Array Name
  size : Nat
  terms : Array Hash
  deriving Inhabited

/-- What the comparison needs of a theorem: the size and hash of its statement key, and the hash of
its type up to binder names and kinds, universe levels and metadata only. -/
structure ThmRecord where
  name : Name
  line : Nat
  aliasOf : Option Name
  size : Nat
  key : Hash
  exact : Hash
  deriving Inhabited

/-- What the comparison needs of a module. `source` is the hash of a library module's source file:
a record stands in for the module while the source is unchanged. -/
structure Record where
  source : UInt64 := 0
  imports : Array Name
  defs : Array DefRecord := #[]
  thms : Array ThmRecord
  deriving Inhabited

/-- Copies of names that do not refer to the mapped file the names come from. -/
partial def copyName (n : Name) : StateM (Std.HashMap Name Name) Name := do
  if let some c := (← get)[n]? then return c
  let c ← match n with
    | .anonymous => return .anonymous
    | .str p s => pure (.str (← copyName p) (String.fromUTF8! s.toUTF8))
    | .num p k => pure (.num (← copyName p) k)
  modify (·.insert c c)
  return c

/-- A copy of a record that does not refer to the mapped file it was made from. -/
def Record.copy (r : Record) : Record := StateT.run' (s := {}) (m := Id) do
  return { r with
    imports := ← r.imports.mapM copyName
    defs := ← r.defs.mapM fun d => return { d with
      name := ← copyName d.name
      aliasOf := ← d.aliasOf.mapM copyName
      uses := ← d.uses.mapM copyName }
    thms := ← r.thms.mapM fun t => return { t with
      name := ← copyName t.name, aliasOf := ← t.aliasOf.mapM copyName } }

/-- The records of the library and of everything it imports. -/
structure Index where
  library : Std.HashMap Name Record := {}
  dependencies : Std.HashMap Name Record := {}

/-- Whether one of two declarations is built from the other: one body mentions the other (or a
constructor or field of it), or one name extends the other. -/
def related (a b : DefRecord) : Bool :=
  a.name.isPrefixOf b.name || b.name.isPrefixOf a.name ||
    a.uses.any (b.name.isPrefixOf ·) || b.uses.any (a.name.isPrefixOf ·)

/-- Parse `a-b,c-d` into line ranges, or `*` into `none` (the whole module). -/
def parseRanges (spec : String) : Option (Array (Nat × Nat)) :=
  if spec == "*" then none else
  some <| (spec.splitOn ",").toArray.filterMap fun r =>
    match r.splitOn "-" with
    | [a, b] => do pure (← a.toNat?, ← b.toNat?)
    | [a] => a.toNat?.map fun a => (a, a)
    | _ => none

unsafe def declRanges (entries : Array (Name × Array EnvExtensionEntry)) :
    NameMap DeclarationRanges := Id.run do
  let mut ranges : NameMap DeclarationRanges := {}
  for (ext, es) in entries do
    if ext == `Lean.declRangeExt then
      for e in es do
        let (n, r) := (unsafeCast e : Name × DeclarationRanges)
        ranges := ranges.insert n r
  return ranges

/-- The instances, structure projections and deprecated declarations of a module. -/
unsafe def skipped (entries : Array (Name × Array EnvExtensionEntry)) : NameSet := Id.run do
  let mut out : NameSet := {}
  for (ext, es) in entries do
    if ext == `Lean.projectionFnInfoExt then
      for e in es do
        out := out.insert (unsafeCast e : Name × ProjectionFunctionInfo).1
    if ext == `Lean.Meta.instanceExtension then
      for e in es do
        let entry := match (unsafeCast e : ScopedEnvExtension.Entry Meta.InstanceEntry) with
          | .global a => a
          | .scoped _ a => a
        if let some n := entry.globalName? then out := out.insert n
    if ext == `Lean.Linter.deprecatedAttr then
      for e in es do
        out := out.insert (unsafeCast e : Name × Linter.DeprecationEntry).1
  return out

def nameJson (n : Name) : Json := toJson (privateToUserName n).toString

/-- The requests on standard input. -/
structure Requests where
  modules : Array Name := #[]
  lineRequests : Std.HashMap Name (Option (Array (Nat × Nat))) := {}
  wanted : NameSet := {}
  theorems : Bool := false
  both : Bool := false
  external : Bool := false
  index : Option System.FilePath := none
  save : Option System.FilePath := none

/-- Merge two line-range requests for the same module (`none` means the whole module `*`). -/
def mergeLineRequest (old new : Option (Array (Nat × Nat))) : Option (Array (Nat × Nat)) :=
  match old, new with
  | none, _ | _, none => none
  | some rs1, some rs2 => some (rs1 ++ rs2)

def readRequests : IO Requests := do
  let stdin ← IO.getStdin
  let mut r : Requests := {}
  let mut seenModules : NameSet := {}
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    match (line.trimAscii.toString.splitOn " ").filter (· ≠ "") with
    | ["env", m] =>
      let m := m.toName
      unless seenModules.contains m do
        seenModules := seenModules.insert m
        r := { r with modules := r.modules.push m }
    | ["lines", m, spec] =>
      let m := m.toName
      let modules := if seenModules.contains m then r.modules else r.modules.push m
      seenModules := seenModules.insert m
      let parsed := parseRanges spec
      let merged := match r.lineRequests[m]? with
        | some prev => mergeLineRequest prev parsed
        | none => parsed
      r := { r with modules, lineRequests := r.lineRequests.insert m merged }
    | ["decl", n] => r := { r with wanted := r.wanted.insert n.toName }
    | ["theorems"] => r := { r with theorems := true }
    | ["both"] => r := { r with both := true }
    | ["external"] => r := { r with external := true }
    | ["index", path] => r := { r with index := some path }
    | ["save", path] => r := { r with save := some path }
    | [] => pure ()
    | _ => throw <| IO.userError s!"cannot parse the request {line.trimAscii}"
  return r

/-- A listed module read from its build outputs: the part holding all its declarations, their
ranges, and the declarations to leave out. -/
structure Module where
  imports : Array Name
  constants : Array ConstantInfo
  byName : Std.HashMap Name ConstantInfo
  ranges : NameMap DeclarationRanges
  skip : NameSet
  deriving Inhabited

/-- The mapped parts of a listed module, or `none` without build outputs. The last part holds all
its declarations. -/
unsafe def readParts (libDir : System.FilePath) (mod : Name) :
    IO (Option (Array (ModuleData × CompactedRegion))) := do
  let base := modToFilePath libDir mod "olean"
  unless ← base.pathExists do return none
  let split ← (base.addExtension "private").pathExists
  let server ← (base.addExtension "server").pathExists
  unless split == server do
    throw <| IO.userError s!"incomplete split module outputs for {base}"
  let parts ← readModuleDataParts <|
    if split then #[base, base.addExtension "server", base.addExtension "private"] else #[base]
  let some (exported, _) := parts[0]? | throw <| IO.userError s!"cannot read {base}"
  unless exported.isModule == split do
    throw <| IO.userError s!"incomplete split module outputs for {base}"
  return some parts

unsafe def Module.ofParts (parts : Array (ModuleData × CompactedRegion)) : Module := Id.run do
  let some (data, _) := parts.back? | return default
  return {
    imports := data.imports.map (·.module), constants := data.constants
    byName := .ofList (data.constants.toList.map fun c => (c.name, c))
    ranges := declRanges data.entries, skip := skipped data.entries }

/-- Whether a declaration's code, from its declared name to its end, overlaps the lines requested
for its module. -/
def inLines (request : Option (Option (Array (Nat × Nat)))) (range : Option DeclarationRanges) :
    Bool :=
  match request, range with
  | some none, _ => true
  | some (some rs), some r =>
    rs.any fun (lo, hi) => lo ≤ r.range.endPos.line && r.selectionRange.pos.line ≤ hi
  | _, _ => false

/-- The body of a definition or inductive type, and the names to replace by a placeholder. -/
def Module.body? (m : Module) : ConstantInfo → Option (Expr × NameSet)
  | .defnInfo v => some (v.value, {})
  | .inductInfo v =>
    let types := v.ctors.filterMap fun n => (m.byName[n]?).map (·.type)
    some (mkAppN (.const `_ctors []) types.toArray, v.all.foldl (·.insert ·) {})
  | _ => none

/-- The eligible definitions and inductive types of a module. -/
unsafe def defRecords (minSize : Nat) (wanted : NameSet) (m : Module) : Array DefRecord :=
  m.constants.filterMap fun c => do
    let (body, self) ← m.body? c
    -- Instances, projections and deprecated declarations, with definitions generated in them.
    let skipped := m.skip.contains c.name || m.skip.contains c.name.getPrefix
    if isGenerated c.name || (skipped && !wanted.contains c.name) then none
    let (size, big) := bigSubterms minSize self body
    some {
      name := c.name, aliasOf := aliasTarget? body, size, terms := big.keysArray
      line := ((m.ranges.find? c.name).map (·.selectionRange.pos.line)).getD 0
      uses := body.getUsedConstants.filter (· != `_ctors) }

/-! ### Statement keys -/

namespace Statement

/-- `Type`, standing for every sort that is not `Prop`. -/
def typeSort : Expr := .sort (.succ .zero)

/-- An application with `≥`, `>` and `≠` unfolded, the sides of `=` and `↔` in a fixed order, and
the default value of an `optParam` or `autoParam` dropped. -/
def unfold (f : Expr) (args : Array Expr) : Expr :=
  match f, args with
  | .const ``GE.ge _, #[α, i, a, b] => mkApp4 (.const ``LE.le []) α i b a
  | .const ``GT.gt _, #[α, i, a, b] => mkApp4 (.const ``LT.lt []) α i b a
  | .const ``Ne _, #[α, a, b] => .app (.const ``Not []) (eq α a b)
  | .const ``Eq _, #[α, a, b] => eq α a b
  | .const ``Iff _, #[a, b] => if b.lt a then mkApp2 f b a else mkApp2 f a b
  | .const ``optParam _, #[α, _] => α
  | .const ``autoParam _, #[α, _] => α
  | _, _ => mkAppN f args
where
  eq (α a b : Expr) : Expr :=
    if b.lt a then mkApp3 (.const ``Eq []) α b a else mkApp3 (.const ``Eq []) α a b

/-- Erase binder names, binder kinds, universe levels (keeping whether a sort is `Prop`) and
metadata, keeping bound variables and the sharing of `e`. With `norm`, also `unfold` every
application. -/
unsafe def erase (norm : Bool) (e : Expr) : StateM (Std.HashMap USize Expr) Expr := do
  let key := ptrAddrUnsafe e
  if let some r := (← get)[key]? then return r
  let r ← match e with
    | .sort l => pure (if l.normalize.isZero then .sort .zero else typeSort)
    | .const n _ => pure (.const n [])
    | .app .. => do
      let f ← erase norm e.getAppFn
      let args ← e.getAppArgs.mapM (erase norm)
      pure (if norm then unfold f args else mkAppN f args)
    | .lam _ t b _ => do pure (.lam `x (← erase norm t) (← erase norm b) .default)
    | .forallE _ t b _ => do pure (.forallE `x (← erase norm t) (← erase norm b) .default)
    | .letE _ t v b _ => do
      pure (.letE `x (← erase norm t) (← erase norm v) (← erase norm b) false)
    | .mdata _ b => erase norm b
    | .proj s i b => do pure (.proj s i (← erase norm b))
    | e => pure e
  modify (·.insert key r)
  return r

/-- A binder of a `∀`. -/
structure Binder where
  name : Name
  type : Expr
  info : BinderInfo
  deriving Inhabited

/-- The binders of the leading `∀`s of `e`, and what follows them. -/
partial def telescope (e : Expr) (bs : Array Binder := #[]) : Array Binder × Expr :=
  match e with
  | .forallE name type b info => telescope b (bs.push { name, type, info })
  | .mdata _ b => telescope b bs
  | e => (bs, e)

/-- `e` with the binders of its leading `∀`s in a canonical order. The *premises*, the binders that
no later binder and nothing after the binders depends on (hypotheses, mostly), come last, ordered
by their erased types. Each other instance-implicit binder comes as early as the binders it
depends on allow, those that become available together ordered by their erased types. The other
binders keep their order. Ties keep the original order. -/
unsafe def canonicalBinders (e : Expr) : Expr := Id.run do
  let (bs, body) := telescope e
  let n := bs.size
  if n < 2 then return e
  let xs : Array Expr := (Array.range n).map fun i => .fvar ⟨.num `_x i⟩
  let types := (Array.range n).map fun i => bs[i]!.type.instantiateRevRange 0 i xs
  let deps := (Array.range n).map fun i =>
    (Array.range i).filter fun j => bs[i]!.type.hasLooseBVar (i - 1 - j)
  let premise := (Array.range n).map fun i =>
    !body.hasLooseBVar (n - 1 - i) && !deps.any (·.contains i)
  let float := (Array.range n).map fun i => bs[i]!.info.isInstImplicit && !premise[i]!
  let premises := (Array.range n).filter (premise[·]!)
  let mut pos : Array (Option Nat) := Array.replicate n none
  let mut order : Array Nat := #[]
  let mut nextSpine := 0
  -- The type of binder `i` written over the positions of the binders placed so far, compared
  -- erased.
  let keyOf (pos : Array (Option Nat)) (i : Nat) : Expr :=
    let marks := pos.map fun p => Expr.fvar ⟨.num `_p (p.getD n)⟩
    (erase true (types[i]!.replaceFVars xs marks)).run' {}
  for _ in [0:n - premises.size] do
    -- The available instance binder with the least type, otherwise the next other binder, whose
    -- dependencies are then all placed.
    let mut pick : Option (Nat × Expr) := none
    for i in [0:n] do
      if !float[i]! || pos[i]!.isSome || !deps[i]!.all (pos[·]!.isSome) then continue
      let key := keyOf pos i
      if pick.all fun (_, k) => key.lt k then pick := some (i, key)
    let mut i := 0
    match pick with
    | some (j, _) => i := j
    | none =>
      while float[nextSpine]! || premise[nextSpine]! do nextSpine := nextSpine + 1
      i := nextSpine
      nextSpine := nextSpine + 1
    pos := pos.set! i (some order.size)
    order := order.push i
  -- The premises depend only on placed binders.
  let keyed := premises.map fun i => (i, keyOf pos i)
  order := order ++ (keyed.qsort fun (i, k) (j, l) => k.lt l || (!l.lt k && i < j)).map (·.1)
  if order == Array.range n then return e
  let ys := order.map (xs[·]!)
  let mut r := (body.instantiateRev xs).abstract ys
  for k' in [0:n] do
    let k := n - 1 - k'
    let b := bs[order[k]!]!
    r := .forallE b.name (types[order[k]!]!.abstractRange k ys) r b.info
  return r

/-- The key of a statement up to binder names and kinds, universe levels and metadata only. -/
unsafe def exactKey (type : Expr) : Expr := (erase false type).run' {}

/-- Normalize the core `Fin` adapter for built-in list lookup and ignore its bounds proof.
The proof marker is only part of a comparison key, never an expression to elaborate. -/
partial def normalizeListGetElem (e : Expr) : Expr :=
  e.replace fun t => Id.run do
    unless t.isAppOfArity ``GetElem.getElem 8 do return none
    let mut args := t.getAppArgs
    let inst := args[4]!
    if inst.isAppOfArity ``Fin.instGetElemFinVal 5 then
      let finArgs := inst.getAppArgs
      args := args.set! 1 (.const ``Nat [])
      args := args.set! 3 finArgs[2]!
      args := args.set! 4 finArgs[4]!
      args := args.set! 6 (mkApp2 (.const ``Fin.val []) finArgs[3]! args[6]!)
    unless args[1]!.isConstOf ``Nat &&
        args[4]!.isAppOfArity ``List.instGetElemNatLtLength 1 do return none
    args := args.set! 7 (.sort .zero)
    return some (mkAppN t.getAppFn (args.map normalizeListGetElem))

/-- The statement key (see the module documentation). -/
unsafe def key (type : Expr) : Expr :=
  (erase true (canonicalBinders (normalizeListGetElem type))).run' {}

end Statement

/-- The record of a theorem; `aliasOf` needs its proof, which only the library's theorems have. -/
unsafe def thmRecord (c : ConstantInfo) (line : Nat) (aliasOf : Option Name) : ThmRecord :=
  let (key, size) := hashSize (Statement.key c.type)
  { name := c.name, line, aliasOf, size, key, exact := (hashSize (Statement.exactKey c.type)).1 }

/-- The record of a module of the library, private declarations included. -/
unsafe def libraryRecord (minSize : Nat) (wanted : NameSet) (source : UInt64) (m : Module) :
    Record where
  source
  imports := m.imports
  defs := defRecords minSize wanted m
  thms := m.constants.filterMap fun c => do
    let .thmInfo v := c | none
    if isGeneratedTheorem c.name ||
      (m.skip.contains c.name && !wanted.contains (privateToUserName c.name)) then none
    some (thmRecord c (((m.ranges.find? c.name).map (·.selectionRange.pos.line)).getD 0)
      (aliasTarget? v.value))

/-- The record of a module of the library, with the regions of its parts, to which nothing refers
any more. Not inlined, so that the references to `parts` end before the caller frees the regions. -/
@[noinline] unsafe def detachedRecord (minSize : Nat) (wanted : NameSet) (source : UInt64)
    (parts : Array (ModuleData × CompactedRegion)) : Record × Array CompactedRegion :=
  ((libraryRecord minSize wanted source (.ofParts parts)).copy, parts.map (·.2))

/-- The record of a module that the library imports: its public theorems, which the public part of
a module exports as axioms. -/
unsafe def dependencyRecord (data : ModuleData) : Record :=
  let skip := skipped data.entries
  { imports := data.imports.map (·.module)
    thms := data.constants.filterMap fun c =>
      if (c matches .thmInfo _ | .axiomInfo _) && !isPrivateName c.name &&
          !isGeneratedTheorem c.name && !skip.contains c.name then
        some (thmRecord c 0 none)
      else none }

/-! ### Reading the environment -/

/-- Apply `f` to every element in parallel. -/
def parallelMap {α β : Type} (xs : Array α) (f : α → IO β) : IO (Array β) := do
  let tasks ← xs.mapM fun x => IO.asTask (f x)
  tasks.mapM fun t => do IO.ofExcept (← IO.wait t)

/-- The hash of a library module's source file, or `none` without one. -/
def sourceHash (mod : Name) : IO (Option UInt64) := do
  let path := modToFilePath "." mod "lean"
  if ← path.pathExists then return some (hash (← IO.FS.readBinFile path)) else return none

/-- A listed module. `module` is present when its declarations are examined. -/
structure Entry where
  name : Name
  record : Record
  module : Option Module := none
  deriving Inhabited

/-- The listed modules with their records, taken from the index where that is current and from the
build outputs otherwise, and the names of the modules that have neither. Only the examined modules
stay mapped: the library has more files than a process may map by default. -/
unsafe def readEntries (libDir : System.FilePath) (minSize : Nat) (req : Requests) (index : Index) :
    IO (Array Entry × Array Name) := do
  let found ← parallelMap req.modules fun name => do
    let source ← sourceHash name
    let examined := !req.wanted.isEmpty || req.lineRequests.contains name
    if !examined then
      if let some record := index.library[name]? then
        if some record.source == source then return some { name, record : Entry }
    let some parts ← readParts libDir name | return none
    if examined then
      let m := .ofParts parts
      return some {
        name, record := libraryRecord minSize req.wanted (source.getD 0) m, module := some m }
    let (record, regions) := detachedRecord minSize req.wanted (source.getD 0) parts
    for region in regions.reverse do region.free
    return some { name, record }
  let missing := (req.modules.zip found).filterMap fun (n, e) => if e.isNone then some n else none
  return (found.filterMap id, missing)

/-- The records of the modules that `roots` import, directly or not, other than those in `listed`,
leaving out those that cannot be found or read. -/
unsafe def dependencyRecords (index : Index) (roots : Array Name) (listed : NameSet) :
    IO (Std.HashMap Name Record) := do
  initSearchPath (← findSysroot)
  let mut out : Std.HashMap Name Record := {}
  let mut seen := listed
  let mut next := roots
  while !next.isEmpty do
    let mut level := #[]
    for name in next do
      unless seen.contains name do
        seen := seen.insert name
        level := level.push name
    let records ← parallelMap level fun name => do
      if let some r := index.dependencies[name]? then return some r
      try return some (dependencyRecord (← readModuleData (← findOLean name)).1)
      catch _ => return none
    next := #[]
    for name in level, record? in records do
      if let some r := record? then
        out := out.insert name r
        next := next ++ r.imports
  return out

/-! ### Comparing records -/

def printRow (fields : List (String × Json)) : IO Unit := do
  (← IO.getStdout).putStrLn (Json.mkObj fields).compress

/-- A large subterm of an examined body, and the declarations that contain it. -/
private structure Shared where
  size : Nat
  expr : Expr
  examined : Array Nat := #[]
  occurrences : Array Nat := #[]

unsafe def compareDefs (req : Requests) (entries : Array Entry) (missing : Array Name)
    (minSize maxShared : Nat) : IO Unit := do
  let decls := entries.flatMap fun e => e.record.defs.map fun d => (e, d)
  let isExamined := fun (e : Entry) (d : DefRecord) => req.wanted.contains d.name ||
    (!isPrivateName d.name &&
      inLines req.lineRequests[e.name]? (e.module.bind (·.ranges.find? d.name)))
  let examined := decls.map fun (e, d) => isExamined e d
  let index : Std.HashMap Name Nat := .ofList (decls.mapIdx fun i (_, d) => (d.name, i)).toList
  let mut shared : Std.HashMap Hash Shared := {}
  for h : i in [0:decls.size] do
    let (e, d) := decls[i]
    unless examined[i]! do continue
    if let some t := d.aliasOf.bind (index[·]?) then
      let (et, dt) := decls[t]!
      unless d.name.isPrefixOf dt.name do
        printRow [("alias", nameJson d.name), ("am", toJson e.name.toString),
          ("al", toJson d.line), ("b", nameJson dt.name), ("bm", toJson et.name.toString),
          ("bl", toJson dt.line), ("bp", toJson (isPrivateName dt.name))]
    let some (body, self) := e.module.bind fun m => m.byName[d.name]?.bind m.body? | continue
    for (h, size, expr) in (bigSubterms minSize self body).2 do
      let s := shared.getD h { size, expr }
      shared := shared.insert h { s with examined := s.examined.push i }
  for h : i in [0:decls.size] do
    for h in decls[i].2.terms do
      if shared.contains h then
        shared := shared.modify h fun s => { s with occurrences := s.occurrences.push i }
  -- For each pair, the largest subterm shared by few enough declarations.
  let mut best : Std.HashMap (Nat × Nat) (Nat × Expr) := {}
  for (_, s) in shared do
    if s.occurrences.size < 2 || s.occurrences.size > maxShared then continue
    for a in s.examined do
      for b in s.occurrences do
        if a == b || (examined[b]! && b < a) then continue
        if related decls[a]!.2 decls[b]!.2 then continue
        if s.size > ((best[(a, b)]?).map (·.1)).getD 0 then
          best := best.insert (a, b) (s.size, s.expr)
  let pairs := best.toArray.qsort fun ((a, b), (s, _)) ((a', b'), (s', _)) =>
    s > s' || (s == s' && (a < a' || (a == a' && b < b')))
  for ((a, b), (size, expr)) in pairs do
    let (ea, da) := decls[a]!
    let (eb, db) := decls[b]!
    let constants := expr.getUsedConstants.filter (· != `_self)
    printRow [("pair", toJson size), ("a", nameJson da.name), ("am", toJson ea.name.toString),
      ("al", toJson da.line), ("b", nameJson db.name), ("bm", toJson eb.name.toString),
      ("bl", toJson db.line), ("bp", toJson (isPrivateName db.name)), ("bx", toJson examined[b]!),
      ("as", toJson da.size), ("bs", toJson db.size),
      ("c", toJson (constants.map (·.toString)))]
  printRow [("examined", toJson (examined.countP id)), ("modules", toJson entries.size),
    ("missing", toJson (missing.map (·.toString)))]

unsafe def compareTheorems (req : Requests) (index : Index) (entries : Array Entry)
    (missing : Array Name) : IO Unit := do
  let thms := entries.flatMap fun e => e.record.thms.map fun t => (e, t)
  let examined := thms.map fun (e, t) => req.wanted.contains (privateToUserName t.name) ||
    inLines req.lineRequests[e.name]? (e.module.bind (·.ranges.find? t.name))
  -- Only the groups with an examined theorem are reported.
  let mut groups : Std.HashMap Hash (Array Nat) := {}
  for h : i in [0:thms.size] do
    if examined[i]! then groups := groups.insert thms[i].2.key #[]
  for h : i in [0:thms.size] do
    groups := groups.modify thms[i].2.key (·.push i)
  let mut external : Std.HashMap Hash (Array (Name × ThmRecord)) := {}
  let mut externalCount := 0
  if req.external && !groups.isEmpty then
    let listed : NameSet := req.modules.foldl (·.insert ·) {}
    let mut queue := entries.flatMap (·.record.imports)
    let records ← dependencyRecords index queue listed
    let mut seen := listed
    repeat
      let some name := queue.back? | break
      queue := queue.pop
      if seen.contains name then continue
      seen := seen.insert name
      let some record := records[name]? | continue
      externalCount := externalCount + 1
      queue := queue ++ record.imports
      for t in record.thms do
        if groups.contains t.key then
          external := external.insert t.key ((external.getD t.key #[]).push (name, t))
  let mut rows : Array (Nat × String × List (String × Json)) := #[]
  for (key, is) in groups do
    let ext := external.getD key #[]
    if is.size + ext.size < 2 then continue
    let first := thms[is[0]!]!.2
    let exact := is.all (thms[·]!.2.exact == first.exact) && ext.all (·.2.exact == first.exact)
    let members := is.map fun i =>
      let (e, t) := thms[i]!
      Json.mkObj [("n", nameJson t.name), ("m", toJson e.name.toString), ("l", toJson t.line),
        ("p", toJson (isPrivateName t.name)), ("x", toJson examined[i]!),
        ("al", (t.aliasOf.map nameJson).getD Json.null)]
    let ext := (ext.extract 0 5).map fun (m, t) =>
      Json.mkObj [("n", nameJson t.name), ("m", toJson m.toString)]
    rows := rows.push (first.size, (privateToUserName first.name).toString,
      [("group", toJson first.size), ("exact", toJson exact), ("thms", toJson members),
        ("ext", toJson ext)])
  for (_, _, row) in rows.qsort fun (s, n, _) (s', n', _) => s > s' || (s == s' && n < n') do
    printRow row
  printRow [("examined", toJson (examined.countP id)), ("theorems", toJson thms.size),
    ("modules", toJson entries.size), ("external", toJson externalCount),
    ("missing", toJson (missing.map (·.toString)))]

unsafe def run (libDir : System.FilePath) (minSize maxShared : Nat) : IO Unit := do
  let req ← readRequests
  let index ← match req.index with
    | some path => pure (← CompactedRegion.read (α := Index) path #[]).1
    | none => pure {}
  let (entries, missing) ← readEntries libDir minSize req index
  if let some path := req.save then
    let listed : NameSet := req.modules.foldl (·.insert ·) {}
    let index : Index := {
      library := .ofList (entries.toList.map fun e => (e.name, e.record))
      dependencies := ← dependencyRecords index (entries.flatMap (·.record.imports)) listed }
    let _ ← CompactedRegion.save path `CslibFrontierScripts.ParallelDefs.index index #[] none
    return
  if !req.theorems || req.both then compareDefs req entries missing minSize maxShared
  if req.theorems || req.both then compareTheorems req index entries missing

end CslibFrontierScripts.ParallelDefs

unsafe def main (args : List String) : IO Unit := do
  let libDir := args.headD ".lake/build/lib/lean"
  let minSize := (args[1]?.bind String.toNat?).getD 300
  let maxShared := (args[2]?.bind String.toNat?).getD 8
  CslibFrontierScripts.ParallelDefs.run libDir minSize maxShared
