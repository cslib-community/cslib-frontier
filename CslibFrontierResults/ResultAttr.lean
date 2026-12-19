/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (inline result attribute prototype for RFC #18324)

public meta import Lean

/-!
# Inline `@[result ...]` attribute and structural `statementHash` (RFC #18324 prototype)

Prototype for RFC #18324 decoupling theorem registration from asynchronous primary-source
verification. `@[result id := ..., topic := ..., sources := [...]]` records metadata and a
deterministic 128-bit `statementHash` over the theorem's elaborated type (modulo binder and
universe-parameter renaming) plus transitively referenced local definitions.
-/

public meta section

namespace CslibFrontierResults

open Lean Meta Elab

private def fmix64 (x : UInt64) : UInt64 :=
  let x := (x ^^^ (x >>> 33)) * 0xff51afd7ed558ccd
  let x := (x ^^^ (x >>> 33)) * 0xc4ceb9fe1a85ec53
  x ^^^ (x >>> 33)

/-- Deterministic 128-bit lowercase hex digest (dual-lane FNV-1a + Murmur3 `fmix64`) of UTF-8
bytes; decoupled from statement serialization so SHA-256 can be dropped in directly. -/
def hash128Hex (input : String) : String := Id.run do
  let bytes := input.toUTF8
  let mut h1 : UInt64 := 0xcbf29ce484222325
  let mut h2 : UInt64 := 0x84222325cbf29ce4
  for i in [:bytes.size] do
    let b := (bytes.get! i).toUInt64
    h1 := (h1 ^^^ b) * 0x100000001b3
    h2 := (h2 ^^^ (b + (i.toUInt64 &&& 0xff) + 0x9e)) * 0x100000001b5
  let n := bytes.size.toUInt64
  let hex := "0123456789abcdef".toList.toArray
  let mut out := ""
  for w in #[fmix64 (h1 ^^^ n), fmix64 (h2 ^^^ (h1 >>> 17) ^^^ (n * 0x9e3779b97f4a7c15))] do
    for s in [:16] do out := out.push hex[((w >>> ((15 - s).toUInt64 * 4)) &&& 0xf).toNat]!
  return out

private def encStr (s : String) : String := s!"{s.utf8ByteSize}:{s};"
private def encBI : BinderInfo → String
  | .default => "d" | .implicit => "i" | .strictImplicit => "s" | .instImplicit => "c"
private partial def encLevel (lp : List Name) (u : Level) : String :=
  match u.normalize with
  | .zero => "0" | .succ v => "s" ++ encLevel lp v
  | .max v w => "m" ++ encLevel lp v ++ encLevel lp w
  | .imax v w => "i" ++ encLevel lp v ++ encLevel lp w
  | .param n => match lp.idxOf? n with | some i => s!"p{i};" | none => "P" ++ encStr n.toString
  | .mvar id => "q" ++ encStr id.name.toString
private partial def encExpr (lp : List Name) : Expr → String
  | .bvar i => s!"B{i};" | .fvar id => "V" ++ encStr id.name.toString
  | .mvar id => "M" ++ encStr id.name.toString | .sort u => "S" ++ encLevel lp u
  | .const n us => s!"C{encStr n.toString}{us.length};{String.join (us.map (encLevel lp))}"
  | .app f a => "A" ++ encExpr lp f ++ encExpr lp a
  | .lam _ ty b bi => "L" ++ encBI bi ++ encExpr lp ty ++ encExpr lp b
  | .forallE _ ty b bi => "F" ++ encBI bi ++ encExpr lp ty ++ encExpr lp b
  | .letE _ ty v b _ => "Z" ++ encExpr lp ty ++ encExpr lp v ++ encExpr lp b
  | .lit (.natVal n) => s!"N{n};" | .lit (.strVal s) => "T" ++ encStr s
  | .mdata _ e => encExpr lp e | .proj n i s => s!"P{encStr n.toString}{i};{encExpr lp s}"

private def isTrackedConst (env : Environment) (declName : Name) : Bool :=
  match env.getModuleIdxFor? declName with
  | none => true
  | some idx =>
    let r := env.header.moduleNames[idx.toNat]!.getRoot
    r == `CslibFrontier || r == `CslibFrontierTests

private def encDepInfo (name : Name) (info : ConstantInfo) : String :=
  let lp := info.levelParams
  let head := s!"{encStr name.toString}{lp.length};{encExpr lp info.type}"
  match info with
  | .defnInfo v => "D" ++ head ++ "V" ++ encExpr lp v.value
  | .opaqueInfo v => "O" ++ head ++ "V" ++ encExpr lp v.value
  | .inductInfo v =>
    let cs := String.join (v.ctors.map (encStr ·.toString))
    s!"I{head}{v.numParams};{v.numIndices};{v.ctors.length};{cs}"
  | .ctorInfo v => s!"K{head}{v.cidx};{v.numParams};{v.numFields};"
  | .thmInfo _ => "H" ++ head | .axiomInfo _ => "X" ++ head
  | .quotInfo _ => "Q" ++ head | .recInfo _ => "R" ++ head

/-- Collect transitively referenced local (`CslibFrontier.*`, `CslibFrontierTests.*`, or current
module) declarations reachable from `rootType`, skipping theorem proof bodies. -/
def collectTrackedDeps (env : Environment) (rootDecl : Name) (rootType : Expr)
    (overrides : NameMap ConstantInfo := {}) : Array (Name × ConstantInfo) := Id.run do
  let mut visited : NameSet := ({} : NameSet).insert rootDecl
  let mut queue := rootType.getUsedConstants
  let mut deps : Array (Name × ConstantInfo) := #[]
  while !queue.isEmpty do
    let c := queue.back!
    queue := queue.pop
    if visited.contains c then continue
    visited := visited.insert c
    if !isTrackedConst env c then continue
    let some info := overrides.find? c <|> env.find? c | continue
    deps := deps.push (c, info)
    let extra := match info with
      | .defnInfo v => v.value.getUsedConstants | .opaqueInfo v => v.value.getUsedConstants
      | .inductInfo v => v.ctors.toArray | _ => #[]
    for dep in info.type.getUsedConstants ++ extra do
      if !visited.contains dep then queue := queue.push dep
  return deps.qsort (fun a b => a.1.toString < b.1.toString)

/-- Compute the deterministic 128-bit hex `statementHash` of `declName`'s elaborated type plus its
transitively referenced local definitions (`overrides` supports testing definition edits). -/
def computeStatementHash (declName : Name) (overrides : NameMap ConstantInfo := {}) :
    MetaM String := withoutExporting do
  let env ← getEnv
  let some info := overrides.find? declName <|> env.find? declName
    | throwError "unknown declaration `{declName}`"
  let normType ← instantiateMVars info.type
  let deps := collectTrackedDeps env declName normType overrides
  let hdr := s!"{info.levelParams.length};{encExpr info.levelParams normType}"
  let mut payload := s!"cslib-frontier-stmt-v1\n{hdr}\n"
  for (depName, depInfo) in deps do payload := payload ++ encDepInfo depName depInfo ++ "\n"
  return hash128Hex payload

/-- A source citation `(bibKey, locator, sourceTheorem)` attached inline via `@[result ...]`. -/
structure InlineSource where
  /-- Bibliography key in `references.bib`. -/
  bibKey : String
  /-- Optional section/page locator (e.g. `"§3.3.1"`). -/
  locator : Option String := none
  /-- Optional theorem or section label in the cited source. -/
  sourceTheorem : Option String := none
  deriving Inhabited, BEq, Repr

/-- One theorem registered inline via `@[result ...]` together with its `statementHash`. -/
structure InlineResultEntry where
  /-- Stable kebab-case result identifier. -/
  id : String
  /-- Subject/topic path used to shard `results/attestations/<topic>/<id>.json`. -/
  topic : String
  /-- Fully resolved Lean declaration name. -/
  decl : Name
  /-- Defining Lean module name. -/
  moduleName : Name
  /-- Deterministic structural digest of the theorem statement and tracked transitive defs. -/
  statementHash : String
  /-- Recorded source citations. -/
  sources : Array InlineSource := #[]
  deriving Inhabited, BEq, Repr

/-- Persistent environment extension storing inline `@[result ...]` registrations. -/
initialize inlineResultExt :
    SimplePersistentEnvExtension InlineResultEntry (Array InlineResultEntry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun imported => imported.foldl (· ++ ·) #[]
  }

/-- Optional source metadata literal (`none`, `some "..."`, or bare `"..."`). -/
declare_syntax_cat resultAttrOptStr
syntax ident : resultAttrOptStr
syntax ident str : resultAttrOptStr
syntax str : resultAttrOptStr
/-- One inline source tuple `(bibKey, locator, sourceTheorem)`. -/
declare_syntax_cat resultAttrSource
syntax "(" str "," resultAttrOptStr "," resultAttrOptStr ")" : resultAttrSource
/-- Inline theorem-registration attribute for RFC #18324. Uses non-reserved symbols (`&"..."`) so
`result`, `id`, `topic`, and `sources` remain ordinary identifiers in importing modules. -/
syntax (name := resultAttr) &"result" &"id" ":=" str "," &"topic" ":=" str
  ("," &"sources" ":=" "[" resultAttrSource,* "]")? : attr

private def parseOptStr : Syntax → CoreM (Option String)
  | `(resultAttrOptStr| $k:ident) =>
    if k.getId == `none then pure none else throwErrorAt k "@[result]: expected `none`"
  | `(resultAttrOptStr| $k:ident $s:str) => do
    unless k.getId == `some do throwErrorAt k "@[result]: expected `some \"...\"`"
    if s.getString.trimAscii.isEmpty then throwErrorAt s "@[result]: empty source string"
    pure (some s.getString)
  | `(resultAttrOptStr| $s:str) => do
    if s.getString.trimAscii.isEmpty then throwErrorAt s "@[result]: empty source string"
    pure (some s.getString)
  | _ => throwUnsupportedSyntax

private def parseInlineSource : Syntax → CoreM InlineSource
  | `(resultAttrSource| ($bib:str, $loc:resultAttrOptStr, $thm:resultAttrOptStr)) => do
    if bib.getString.trimAscii.isEmpty then throwErrorAt bib "@[result]: empty bibliography key"
    pure ⟨bib.getString, ← parseOptStr loc, ← parseOptStr thm⟩
  | _ => throwUnsupportedSyntax

private def isValidSlug (s : String) : Bool :=
  !s.isEmpty && s.toList.all (fun c => ('a' ≤ c && c ≤ 'z') || c.isDigit || c == '-') &&
    (s.splitOn "-").all (!·.isEmpty)

initialize registerBuiltinAttribute {
  name := `resultAttr
  descr := "register a theorem inline with a structural statementHash (RFC #18324 prototype)"
  applicationTime := .afterTypeChecking
  add := fun declName stx kind => do
    unless kind == .global do throwError "@[result]: local/scoped attributes are not supported"
    let `(attr| result id := $idStx:str, topic := $topicStx:str
      $[, sources := [$srcList:resultAttrSource,*]]?) := stx | throwUnsupportedSyntax
    let (idVal, topicVal) := (idStx.getString, topicStx.getString)
    unless isValidSlug idVal do
      throwErrorAt idStx "@[result]: id must use lowercase letters, digits or hyphens"
    if topicVal.trimAscii.isEmpty then throwErrorAt topicStx "@[result]: topic must be nonempty"
    if isPrivateName declName then throwError "@[result]: private declarations cannot be registered"
    let env ← getEnv
    let existing := inlineResultExt.getState env
    if existing.any (·.id == idVal) then throwErrorAt idStx "@[result]: duplicate id `{idVal}`"
    if existing.any (·.decl == declName) then throwError "@[result]: duplicate decl `{declName}`"
    let sources ← (srcList.map (·.getElems) |>.getD #[]).mapM parseInlineSource
    let stmtHash ← MetaM.run' do
      unless ← Meta.isProp (← getConstInfo declName).type do
        throwError "@[result]: `{declName}` must be a proposition"
      computeStatementHash declName
    let modName := (env.getModuleIdxFor? declName).map
      (fun i => env.header.moduleNames[i.toNat]!) |>.getD env.mainModule
    modifyEnv (inlineResultExt.addEntry · ⟨idVal, topicVal, declName, modName, stmtHash, sources⟩)
}
/-- Serialize an `InlineResultEntry` to JSON matching `scripts/verify_attestations.py`. -/
def InlineResultEntry.toJson (e : InlineResultEntry) : Json :=
  let srcJson (s : InlineSource) : Json := Json.mkObj [
    ("bibKey", Lean.toJson s.bibKey), ("locator", Lean.toJson s.locator),
    ("sourceTheorem", Lean.toJson s.sourceTheorem)]
  Json.mkObj [
    ("id", Lean.toJson e.id), ("decl", Lean.toJson e.decl.toString),
    ("module", Lean.toJson e.moduleName.toString), ("topic", Lean.toJson e.topic),
    ("statementHash", Lean.toJson e.statementHash), ("sources", Json.arr (e.sources.map srcJson))]
/-- Export all `@[result ...]` entries visible in `env` as a JSON array string. -/
def exportResultExprHashes (env : Environment) (pretty : Bool := false) : String :=
  let payload := Json.arr ((inlineResultExt.getState env).map InlineResultEntry.toJson)
  if pretty then payload.pretty else payload.compress
/-- Elaborator helper logging all `@[result ...]` JSON entries in the current environment. -/
elab "#export_result_hashes" : command => do
  logInfo (exportResultExprHashes (← getEnv) (pretty := true))
end CslibFrontierResults
end
