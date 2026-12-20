/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
-- upstream: local-only (project validation tooling)
import Lean

/-!
# Lean-native AST and whole-module axiom auditor for `scripts/ci/sig_fastlane.py`

Run via `lake env lean --run scripts/FastlaneAudit.lean <subcommand> ...`:

* `audit-source [--lib-dir DIR]... <spec.json>`:
  Parses base and head versions of each modified Lean `module` using Lean 4's own
  `Lean.Parser.parseHeader`, `Lean.Elab.processHeader`, and `Lean.Parser.parseCommand`
  (loaded with the module's exact imported parser tables from built `.olean`s, without
  elaborating the module itself). Fails closed on any parse error, `.missing` node,
  non-`module` file, header delta, or edit outside the strict AST allowlist:
  1. In-place proof-body (`declVal`) edits of existing `theorem` / `lemma` declarations
     (optionally wrapped in identical `... in` command prefixes) whose `declModifiers`,
     `declId`, and `declSig` (all binders, binder names, default values, and type) are
     AST-identical and whose `where` clauses carry no `@[...]` attributes;
  2. Additions, edits, reorderings, or deletions of bare attribute-free `private theorem` /
     `private lemma` helpers (explicit `private`, zero attributes, zero `nonrec`/`meta`/
     `noncomputable`/`unsafe`/`partial`, zero `@[...]` in `where` clauses), while reporting
     `hasPrivateChanges` via exact `(anchorSlot, astKey)` multiset comparison so downstream
     duplicate-theorem checks remain active whenever private helpers change.

* `audit-axioms [--lib-dir DIR]... [--exclude-lib-dir DIR]... < modules.txt`:
  Loads the compiled split `.olean` + `.olean.private` outputs of every listed module
  without executing initializers (`loadExts := false`), sets `env.setExporting false`, and
  walks `kenv.find?` across all 8 `ConstantInfo` cases for every constant in each target
  module's `data.constNames` (including unreachable `private` helpers and `native_decide`
  private axioms), failing closed if any constant transitively depends on an axiom outside
  `{propext, Classical.choice, Quot.sound}`.
-/

namespace CslibFrontierScripts.FastlaneAudit

open Lean

/-! ## Shared path & module validation -/

private def isIdentSegmentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\''

private def validateModuleSegments (mod : String) : IO (List String) := do
  if mod.isEmpty then
    throw <| IO.userError "empty module name"
  let segs := mod.splitOn "."
  for seg in segs do
    if seg.isEmpty || seg == "." || seg == ".." || seg.contains '/' || seg.contains '\\' then
      throw <| IO.userError s!"invalid module name: {mod}"
    let cs := seg.toList
    match cs with
    | [] => throw <| IO.userError s!"invalid module name: {mod}"
    | c0 :: rest =>
      if !(c0.isAlpha || c0 == '_') || !rest.all isIdentSegmentChar then
        throw <| IO.userError s!"invalid module segment {seg} in {mod}"
  return segs

private def canonicalPath (p : System.FilePath) : IO System.FilePath := do
  try
    IO.FS.realPath p
  catch _ =>
    return p

private def configureSearchPath (libDirs : Array System.FilePath)
    (excludeDirs : Array System.FilePath) : IO Unit := do
  let mut excludedReals : Std.HashSet String := {}
  for ex in excludeDirs do
    excludedReals := excludedReals.insert (← canonicalPath ex).toString
  let mut prependReals : Std.HashSet String := {}
  for d in libDirs do
    prependReals := prependReals.insert (← canonicalPath d).toString
  let mut sp ← addSearchPathFromEnv (← getBuiltinSearchPath (← findSysroot))
  let mut filtered : List System.FilePath := []
  for p in sp do
    let pr := (← canonicalPath p).toString
    if !excludedReals.contains pr && !prependReals.contains pr then
      filtered := filtered ++ [p]
  searchPathRef.set (libDirs.toList ++ filtered)

private def moduleOleanPath (libDir : System.FilePath) (segs : List String) : System.FilePath :=
  let rec go (p : System.FilePath) : List String → System.FilePath
    | [] => p
    | [last] => p / (last ++ ".olean")
    | s :: rest => go (p / s) rest
  go libDir segs

/-! ## Subcommand 1: `audit-source` (Lean.Parser.parseCommand AST allowlist) -/

private partial def hasMissing : Syntax → Bool
  | .missing => true
  | .atom _ _ => false
  | .ident _ _ _ _ => false
  | .node _ _ args => args.any hasMissing

private partial def hasAttributesNode : Syntax → Bool
  | .missing => false
  | .atom _ _ => false
  | .ident _ _ _ _ => false
  | .node _ kind args =>
    kind == ``Lean.Parser.Term.attributes || args.any hasAttributesNode

/-- Structural `Syntax` equality ignoring `SourceInfo` (positions and non-doc comments),
while preserving exact node kinds, atoms, doc comments, and identifier spellings. -/
private partial def astEq : Syntax → Syntax → Bool
  | .missing, _ => false
  | _, .missing => false
  | .atom _ v1, .atom _ v2 => v1 == v2
  | .ident _ r1 v1 _, .ident _ r2 v2 _ => v1 == v2 && r1.toString == r2.toString
  | .node _ k1 xs1, .node _ k2 xs2 =>
    if k1 != k2 || xs1.size != xs2.size then false
    else Id.run do
      for i in [:xs1.size] do
        if !astEq xs1[i]! xs2[i]! then
          return false
      return true
  | _, _ => false

/-- Length-prefixed injective encoding of a `Syntax` tree modulo `SourceInfo`. -/
private partial def astKey (s : Syntax) : String :=
  match s with
  | .missing => "M;"
  | .atom _ val => s!"A{val.length}:{val};"
  | .ident _ raw val _ =>
    let rv := raw.toString
    let vs := val.toString
    s!"I{vs.length}:{vs}|{rv.length}:{rv};"
  | .node _ kind args =>
    let ks := kind.toString
    let body := String.join (args.toList.map astKey)
    s!"N{ks.length}:{ks}({args.size})[{body}]"

private def optAstEq : Option Syntax → Option Syntax → Bool
  | none, none => true
  | some a, some b => astEq a b
  | _, _ => false

private structure HeaderImport where
  module : Name
  isExported : Bool
  isMeta : Bool
  importAll : Bool
  deriving BEq

private structure ParsedHeader where
  isModule : Bool
  hasPrelude : Bool
  imports : Array HeaderImport
  deriving BEq

private def parseStructuredHeader (stx : Syntax) : Except String ParsedHeader := do
  if let `(Parser.Module.header| $[module%$modTk?]? $[prelude%$preTk?]? $impStxs*) := stx then
    let isModule := modTk?.isSome
    let hasPrelude := preTk?.isSome
    let mut imps : Array HeaderImport := #[]
    for ist in impStxs do
      if let `(Parser.Module.import| $[public%$pubTk?]? $[meta%$metaTk?]? import $[all%$allTk?]? $mod) := ist then
        imps := imps.push {
          module := mod.getId
          isExported := if isModule then pubTk?.isSome else true
          isMeta := metaTk?.isSome
          importAll := allTk?.isSome
        }
      else
        return ← .error s!"unrecognized import syntax kind {ist.raw.getKind}"
    return { isModule, hasPrelude, imports := imps }
  else
    .error s!"unrecognized module header syntax kind {stx.getKind}"

private def firstErrorMessage (msgs : MessageLog) : IO String := do
  for m in msgs.toList do
    if m.severity == .error then
      return (← m.toString).trimAscii.toString
  return "unspecified parser error"

private def parseAllCommands (inputCtx : Parser.InputContext) (env : Environment)
    (initState : Parser.ModuleParserState) (initMsgs : MessageLog) :
    IO (Except String (Array Syntax)) := do
  let pmctx : Parser.ParserModuleContext := { env := env, options := {} }
  let mut pstate := initState
  let mut msgs := initMsgs
  let mut cmds : Array Syntax := #[]
  repeat
    let (cmd, nextState, nextMsgs) := Parser.parseCommand inputCtx pmctx pstate msgs
    if nextMsgs.hasErrors then
      let msg ← firstErrorMessage nextMsgs
      return .error s!"parse error: {msg}"
    if hasMissing cmd then
      return .error s!"incomplete syntax (.missing) in {cmd.getKind}"
    if Parser.isTerminalCommand cmd then
      break
    if nextState.pos == pstate.pos then
      return .error "parser stalled without advancing"
    cmds := cmds.push cmd
    pstate := nextState
    msgs := nextMsgs
  return .ok cmds

private def isExplicitPrivate (mods : Syntax) : Bool :=
  mods.getKind == ``Lean.Parser.Command.declModifiers &&
  mods.getNumArgs == 7 &&
  (mods.getArg 2).getNumArgs == 1 &&
  ((mods.getArg 2).getArg 0).getKind == ``Lean.Parser.Command.private

private def isExplicitPrivateNoAttrs (mods : Syntax) : Bool :=
  isExplicitPrivate mods &&
  (mods.getArg 1).getNumArgs == 0 &&
  (mods.getArg 3).getNumArgs == 0 &&
  (mods.getArg 4).getNumArgs == 0 &&
  (mods.getArg 5).getNumArgs == 0 &&
  (mods.getArg 6).getNumArgs == 0

private def extractDeclValWhere? (declVal : Syntax) : Option (Option Syntax) :=
  if declVal.getKind == ``Lean.Parser.Command.declValSimple && declVal.getNumArgs == 4 then
    let w := declVal.getArg 3
    some (if w.getNumArgs == 0 then none else some w)
  else if declVal.getKind == ``Lean.Parser.Command.declValEqns && declVal.getNumArgs == 1 then
    let inner := declVal.getArg 0
    if inner.getKind == ``Lean.Parser.Term.matchAltsWhereDecls && inner.getNumArgs == 3 then
      let w := inner.getArg 2
      some (if w.getNumArgs == 0 then none else some w)
    else
      none
  else
    none

private structure TheoremParts where
  prefixes : Array Syntax
  mods : Syntax
  declKind : Name
  kwAtom : Syntax
  declId : Syntax
  declSig : Syntax
  declVal : Syntax
  whereDecls? : Option Syntax

private partial def peelInPrefixes (cmd : Syntax) (acc : Array Syntax) :
    Array Syntax × Syntax :=
  if cmd.getKind == ``Lean.Parser.Command.in && cmd.getNumArgs == 3 then
    match cmd.getArg 1 with
    | .atom _ "in" => peelInPrefixes (cmd.getArg 2) (acc.push (cmd.getArg 0))
    | _ => (acc, cmd)
  else
    (acc, cmd)

private def extractTheoremParts? (cmd : Syntax) : Option TheoremParts := do
  let (prefixes, inner) := peelInPrefixes cmd #[]
  let (mods, declKind, body) ←
    if inner.getKind == ``Lean.Parser.Command.declaration && inner.getNumArgs == 2 then
      let m := inner.getArg 0
      let b := inner.getArg 1
      if b.getKind == ``Lean.Parser.Command.theorem && b.getNumArgs == 4 then
        some (m, b.getKind, b)
      else
        none
    else if (inner.getKind == `lemma || inner.getKind == `Batteries.Tactic.Lemma.lemmaCmd) &&
        inner.getNumArgs == 2 then
      let m := inner.getArg 0
      let grp := inner.getArg 1
      if grp.getNumArgs == 4 then
        some (m, inner.getKind, grp)
      else
        none
    else
      none
  if mods.getKind != ``Lean.Parser.Command.declModifiers || mods.getNumArgs != 7 then
    none
  let kwAtom := body.getArg 0
  let declId := body.getArg 1
  let declSig := body.getArg 2
  let declVal := body.getArg 3
  let whereDecls? ← extractDeclValWhere? declVal
  return { prefixes, mods, declKind, kwAtom, declId, declSig, declVal, whereDecls? }

private def isRemovablePrivate (cmd : Syntax) : Bool :=
  match extractTheoremParts? cmd with
  | some tp => tp.prefixes.isEmpty && isExplicitPrivateNoAttrs tp.mods
  | none => false

private def sameTheoremHeader (a b : TheoremParts) : Bool :=
  a.prefixes.size == b.prefixes.size &&
  Id.run (do
    for i in [:a.prefixes.size] do
      if !astEq a.prefixes[i]! b.prefixes[i]! then
        return false
    return true) &&
  a.declKind == b.declKind &&
  astEq a.mods b.mods &&
  astEq a.kwAtom b.kwAtom &&
  astEq a.declId b.declId &&
  astEq a.declSig b.declSig

private def partitionCommands (cmds : Array Syntax) :
    Array Syntax × Std.HashMap (Nat × String) Nat × Array Syntax := Id.run do
  let mut anchors : Array Syntax := #[]
  let mut privMap : Std.HashMap (Nat × String) Nat := {}
  let mut privCmds : Array Syntax := #[]
  for cmd in cmds do
    if isRemovablePrivate cmd then
      let key := (anchors.size, astKey cmd)
      privMap := privMap.insert key (privMap.getD key 0 + 1)
      privCmds := privCmds.push cmd
    else
      anchors := anchors.push cmd
  return (anchors, privMap, privCmds)

private def mapsEqual (a b : Std.HashMap (Nat × String) Nat) : Bool :=
  a.size == b.size &&
  a.fold (init := true) fun acc k v => acc && b.get? k == some v

private def compareCommandArrays (baseCmds headCmds : Array Syntax) :
    Except String Bool := do
  let (baseAnchors, basePriv, basePrivCmds) := partitionCommands baseCmds
  let (headAnchors, headPriv, headPrivCmds) := partitionCommands headCmds
  for pcmd in basePrivCmds do
    match extractTheoremParts? pcmd with
    | some tp =>
      if let some w := tp.whereDecls? then
        if hasAttributesNode w then
          return ← .error "attributes inside `where` clause of base private theorem helper"
    | none => return ← .error "unexpected base private helper shape"
  for pcmd in headPrivCmds do
    match extractTheoremParts? pcmd with
    | some tp =>
      if let some w := tp.whereDecls? then
        if hasAttributesNode w then
          return ← .error "attributes inside `where` clause of private theorem helper"
    | none => return ← .error "unexpected private helper shape"

  if baseAnchors.size != headAnchors.size then
    return ← .error
      s!"non-private command count changed ({baseAnchors.size} -> {headAnchors.size})"

  let mut hasPrivateChanges := !mapsEqual basePriv headPriv
  for i in [:baseAnchors.size] do
    let b := baseAnchors[i]!
    let h := headAnchors[i]!
    if astEq b h then
      continue
    match extractTheoremParts? b, extractTheoremParts? h with
    | some bt, some ht =>
      if !sameTheoremHeader bt ht then
        return ← .error
          s!"theorem/lemma header, modifiers, binders, or type changed at anchor #{i + 1}"
      if let some w := bt.whereDecls? then
        if hasAttributesNode w then
          return ← .error
            s!"base theorem `where` clause contains attributes at anchor #{i + 1}"
      if let some w := ht.whereDecls? then
        if hasAttributesNode w then
          return ← .error
            s!"edited theorem `where` clause contains attributes at anchor #{i + 1}"
      if isExplicitPrivate ht.mods || !optAstEq bt.whereDecls? ht.whereDecls? then
        hasPrivateChanges := true
    | _, _ =>
      return ← .error
        s!"command outside theorem/lemma proof allowlist changed at anchor #{i + 1} ({b.getKind} -> {h.getKind})"
  return hasPrivateChanges

private structure SourceAuditItem where
  module : String
  baseFile : String
  headFile : String

private structure SourceAuditResult where
  module : String
  ok : Bool
  hasPrivateChanges : Bool
  reason : String

private def SourceAuditResult.toJson (r : SourceAuditResult) : Json :=
  Json.mkObj [
    ("module", Lean.toJson r.module),
    ("ok", Lean.toJson r.ok),
    ("hasPrivateChanges", Lean.toJson r.hasPrivateChanges),
    ("reason", Lean.toJson r.reason)]

private unsafe def auditOneSource (item : SourceAuditItem)
    (envCache : IO.Ref (Array (ParsedHeader × Environment × MessageLog))) :
    IO SourceAuditResult := do
  let fail (reason : String) : SourceAuditResult :=
    { module := item.module, ok := false, hasPrivateChanges := false, reason }
  let _ ← validateModuleSegments item.module
  let baseText ← IO.FS.readFile item.baseFile
  let headText ← IO.FS.readFile item.headFile
  let baseCtx := Parser.mkInputContext baseText item.baseFile
  let headCtx := Parser.mkInputContext headText item.headFile
  let (baseHdrStx, baseState, baseMsgs) ← Parser.parseHeader baseCtx
  let (headHdrStx, headState, headMsgs) ← Parser.parseHeader headCtx
  if baseMsgs.hasErrors then
    return fail s!"base header parse error: {← firstErrorMessage baseMsgs}"
  if headMsgs.hasErrors then
    return fail s!"head header parse error: {← firstErrorMessage headMsgs}"
  if hasMissing baseHdrStx || hasMissing headHdrStx then
    return fail "incomplete module header syntax"
  let baseHdr ← match parseStructuredHeader baseHdrStx with
    | .ok h => pure h
    | .error e => return fail s!"base header rejected: {e}"
  let headHdr ← match parseStructuredHeader headHdrStx with
    | .ok h => pure h
    | .error e => return fail s!"head header rejected: {e}"
  if !baseHdr.isModule || !headHdr.isModule then
    return fail "non-module Lean file requires full build"
  if baseHdr != headHdr || !astEq baseHdrStx headHdrStx then
    return fail "module header or imports changed"

  let cached? := (← envCache.get).find? fun (h, _, _) => h == baseHdr
  let (env, envMsgs) ← match cached? with
    | some (_, e, m) => pure (e, m)
    | none =>
      enableInitializersExecution
      let pair ← Elab.processHeader baseHdrStx {} baseMsgs baseCtx
      envCache.modify (·.push (baseHdr, pair.1, pair.2))
      pure pair
  if envMsgs.hasErrors then
    return fail s!"failed to load imported parser environment: {← firstErrorMessage envMsgs}"

  let baseCmds ← match ← parseAllCommands baseCtx env baseState envMsgs with
    | .ok cs => pure cs
    | .error e => return fail s!"base {e}"
  let headCmds ← match ← parseAllCommands headCtx env headState envMsgs with
    | .ok cs => pure cs
    | .error e => return fail s!"head {e}"

  match compareCommandArrays baseCmds headCmds with
  | .ok hasPriv =>
    return { module := item.module, ok := true, hasPrivateChanges := hasPriv, reason := "" }
  | .error e =>
    return fail e

private def parseSpecJson (specPath : System.FilePath) : IO (Array SourceAuditItem) := do
  let raw ← IO.FS.readFile specPath
  let j ← match Json.parse raw with
    | .ok v => pure v
    | .error e => throw <| IO.userError s!"invalid spec JSON: {e}"
  let arr ← match j.getArr? with
    | .ok a => pure a
    | .error e => throw <| IO.userError s!"expected JSON array in spec: {e}"
  let mut items : Array SourceAuditItem := #[]
  for entry in arr do
    let mod ← match entry.getObjValAs? String "module" with
      | .ok s => pure s
      | .error e => throw <| IO.userError s!"missing module in spec: {e}"
    let bf ← match entry.getObjValAs? String "baseFile" with
      | .ok s => pure s
      | .error e => throw <| IO.userError s!"missing baseFile in spec: {e}"
    let hf ← match entry.getObjValAs? String "headFile" with
      | .ok s => pure s
      | .error e => throw <| IO.userError s!"missing headFile in spec: {e}"
    items := items.push { module := mod, baseFile := bf, headFile := hf }
  return items

private unsafe def runAuditSource (libDirs excludeDirs : Array System.FilePath)
    (specPath : System.FilePath) : IO UInt32 := do
  configureSearchPath libDirs excludeDirs
  let items ← parseSpecJson specPath
  let envCache ← IO.mkRef (#[] : Array (ParsedHeader × Environment × MessageLog))
  let mut results : Array SourceAuditResult := #[]
  let mut allOk := true
  let mut anyPriv := false
  let mut firstReason := ""
  for item in items do
    let res ← auditOneSource item envCache
    results := results.push res
    if !res.ok then
      allOk := false
      if firstReason.isEmpty then
        firstReason := s!"{res.module}: {res.reason}"
    if res.hasPrivateChanges then
      anyPriv := true
  IO.println <| Json.compress <| Json.mkObj [
    ("ok", Lean.toJson allOk),
    ("hasPrivateChanges", Lean.toJson anyPriv),
    ("reason", Lean.toJson firstReason),
    ("results", Json.arr (results.map SourceAuditResult.toJson))]
  return 0

/-! ## Subcommand 2: `audit-axioms` (whole-module `fullData.constants` ceiling) -/

private structure ReachState where
  queue : Array Name
  inQueue : NameHashSet

@[inline] private def pushConst (verifiedClean : @& NameHashSet) (c : Name) (st : ReachState) :
    ReachState :=
  if verifiedClean.contains c || st.inQueue.contains c then st
  else { queue := st.queue.push c, inQueue := st.inQueue.insert c }

@[inline] private def pushExpr (verifiedClean : @& NameHashSet) (e : Expr) (st : ReachState) :
    ReachState := Id.run do
  let mut st := st
  for c in e.getUsedConstants do
    st := pushConst verifiedClean c st
  return st

/-- Transitive axiom check across all 8 `ConstantInfo` cases in `kenv` with `setExporting false`. -/
private def checkDeclarationAxioms (kenv : @& Kernel.Environment) (allowed : @& List Name)
    (verifiedClean : NameHashSet) (root : Name) : NameHashSet × Array Name := Id.run do
  if verifiedClean.contains root then
    return (verifiedClean, #[])
  let mut st : ReachState := { queue := #[root], inQueue := ({} : NameHashSet).insert root }
  let mut disallowed : NameSet := {}
  let mut idx : Nat := 0
  while h : idx < st.queue.size do
    let c := st.queue[idx]
    idx := idx + 1
    match kenv.find? c with
    | some (.axiomInfo v) =>
      if !allowed.contains c then
        disallowed := disallowed.insert c
      st := pushExpr verifiedClean v.type st
    | some (.defnInfo v) =>
      st := pushExpr verifiedClean v.value (pushExpr verifiedClean v.type st)
    | some (.thmInfo v) =>
      st := pushExpr verifiedClean v.value (pushExpr verifiedClean v.type st)
    | some (.opaqueInfo v) =>
      st := pushExpr verifiedClean v.value (pushExpr verifiedClean v.type st)
    | some (.quotInfo _) => pure ()
    | some (.ctorInfo v) =>
      st := pushExpr verifiedClean v.type st
    | some (.recInfo v) =>
      st := pushExpr verifiedClean v.type st
    | some (.inductInfo v) =>
      st := v.ctors.foldl (fun st ctor => pushConst verifiedClean ctor st)
        (pushExpr verifiedClean v.type st)
    | none => pure ()
  if disallowed.isEmpty then
    let mut verifiedClean := verifiedClean
    for u in st.queue do
      verifiedClean := verifiedClean.insert u
    return (verifiedClean, #[])
  else
    return (verifiedClean, disallowed.toArray.qsort Name.lt)

private unsafe def runAuditAxioms (libDirs excludeDirs : Array System.FilePath) : IO UInt32 := do
  configureSearchPath libDirs excludeDirs
  let stdin ← IO.getStdin
  let mut mods : Array (String × List String × Name) := #[]
  let mut seen : Std.HashSet String := {}
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let mod := line.trimAscii.toString
    if mod.isEmpty || seen.contains mod then continue
    let segs ← validateModuleSegments mod
    seen := seen.insert mod
    mods := mods.push (mod, segs, mod.toName)
  if mods.isEmpty then
    IO.println <| Json.compress <| Json.mkObj [
      ("ok", Lean.toJson false),
      ("modules", Lean.toJson (0 : Nat)),
      ("constantsChecked", Lean.toJson (0 : Nat)),
      ("reason", Lean.toJson "no modules supplied on stdin"),
      ("issues", Json.arr #[])]
    return 0

  -- Verify every requested module exists as a split `module` build (`.olean` + `.olean.private`).
  if let some primaryLib := libDirs[0]? then
    for (mod, segs, _) in mods do
      let olean := moduleOleanPath primaryLib segs
      let privOlean : System.FilePath := s!"{olean}.private"
      if !(← olean.pathExists) || !(← privOlean.pathExists) then
        IO.println <| Json.compress <| Json.mkObj [
          ("ok", Lean.toJson false),
          ("modules", Lean.toJson (0 : Nat)),
          ("constantsChecked", Lean.toJson (0 : Nat)),
          ("reason", Lean.toJson s!"missing split .olean/.olean.private for {mod}"),
          ("issues", Json.arr #[])]
        return 0

  let targetSet : NameHashSet := mods.foldl (fun s (_, _, nm) => s.insert nm) {}
  let imports := mods.map fun (_, _, nm) => ({ module := nm } : Lean.Import)
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  Lean.withImportModules imports {} (trustLevel := 1024) fun env => do
    let env := env.setExporting false
    let kenv := env.toKernelEnv
    let mut audited : NameHashSet := {}
    let mut constantsChecked : Nat := 0
    let mut verifiedClean : NameHashSet := {}
    let mut issues : Array Json := #[]
    for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
      if targetSet.contains moduleName then
        audited := audited.insert moduleName
        unless data.isModule do
          issues := issues.push <| Json.mkObj [
            ("module", Lean.toJson moduleName.toString),
            ("name", Lean.toJson "<module>"),
            ("axioms", Json.arr #[Lean.toJson "non-module-olean"])]
          continue
        unless data.constNames.size == data.constants.size do
          issues := issues.push <| Json.mkObj [
            ("module", Lean.toJson moduleName.toString),
            ("name", Lean.toJson "<module>"),
            ("axioms", Json.arr #[Lean.toJson "malformed-const-table"])]
          continue
        for name in data.constNames do
          constantsChecked := constantsChecked + 1
          unless (kenv.find? name).isSome do
            issues := issues.push <| Json.mkObj [
              ("module", Lean.toJson moduleName.toString),
              ("name", Lean.toJson name.toString),
              ("axioms", Json.arr #[Lean.toJson "missing-in-kenv"])]
            continue
          let (clean', disallowed) := checkDeclarationAxioms kenv allowed verifiedClean name
          verifiedClean := clean'
          unless disallowed.isEmpty do
            issues := issues.push <| Json.mkObj [
              ("module", Lean.toJson moduleName.toString),
              ("name", Lean.toJson name.toString),
              ("axioms", Lean.toJson (disallowed.map (·.toString)))]
    let ok := audited.size == targetSet.size && issues.isEmpty
    let reason :=
      if audited.size != targetSet.size then
        s!"expected {targetSet.size} module(s), audited {audited.size}"
      else if !issues.isEmpty then
        s!"{issues.size} non-standard axiom issue(s) found in full module constants"
      else ""
    IO.println <| Json.compress <| Json.mkObj [
      ("ok", Lean.toJson ok),
      ("modules", Lean.toJson audited.size),
      ("constantsChecked", Lean.toJson constantsChecked),
      ("reason", Lean.toJson reason),
      ("issues", Json.arr issues)]
    return 0

/-! ## CLI argument parser -/

private inductive Command
  | auditSource (libDirs excludeDirs : Array System.FilePath) (specPath : System.FilePath)
  | auditAxioms (libDirs excludeDirs : Array System.FilePath)

private def parseFlags :
    List String → Array System.FilePath → Array System.FilePath → Array String →
    Except String (Array System.FilePath × Array System.FilePath × Array String)
  | [], libs, exs, pos => .ok (libs, exs, pos)
  | "--lib-dir" :: dir :: rest, libs, exs, pos => parseFlags rest (libs.push dir) exs pos
  | ["--lib-dir"], _, _, _ => .error "missing argument after --lib-dir"
  | "--exclude-lib-dir" :: dir :: rest, libs, exs, pos => parseFlags rest libs (exs.push dir) pos
  | ["--exclude-lib-dir"], _, _, _ => .error "missing argument after --exclude-lib-dir"
  | arg :: rest, libs, exs, pos =>
    if arg.startsWith "-" then .error s!"unknown option: {arg}"
    else parseFlags rest libs exs (pos.push arg)

private def parseArgs : List String → Except String Command
  | "audit-source" :: rest => do
    let (libs, exs, pos) ← parseFlags rest #[] #[] #[]
    if pos.size != 1 then
      .error "audit-source requires exactly one <spec.json> path"
    else
      .ok (.auditSource libs exs pos[0]!)
  | "audit-axioms" :: rest => do
    let (libs, exs, pos) ← parseFlags rest #[] #[] #[]
    if !pos.isEmpty then
      .error "audit-axioms takes no positional arguments"
    else
      .ok (.auditAxioms libs exs)
  | _ =>
    .error "usage: FastlaneAudit (audit-source [--lib-dir DIR]... <spec.json> | audit-axioms [--lib-dir DIR]...)"

end CslibFrontierScripts.FastlaneAudit

unsafe def main (args : List String) : IO UInt32 :=
  match CslibFrontierScripts.FastlaneAudit.parseArgs args with
  | .ok (.auditSource libs exs specPath) =>
    CslibFrontierScripts.FastlaneAudit.runAuditSource libs exs specPath
  | .ok (.auditAxioms libs exs) =>
    CslibFrontierScripts.FastlaneAudit.runAuditAxioms libs exs
  | .error msg => do
    IO.eprintln s!"error: {msg}"
    return 2
