/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
-- upstream: local-only (project validation tooling)
import Lean
import Lean.Util.CollectAxioms

/-!
# Public declaration signature and axiom snapshots for `scripts/check_sig_unchanged.py`

Run as `lake env lean --run scripts/SigSnapshot.lean [<lib-dir>] < modules.txt`, with one module
name per line on standard input. For every module whose `.olean` exists under `<lib-dir>` (default
`.lake/build/lib/lean`), this tool reads its `.olean` parts (checking split `module` completeness),
imports the present modules with `<lib-dir>` placed first on `LEAN_PATH`, and prints one JSON line
per public non-internal declaration:

* `module`, `name`: the declaring module and fully-qualified constant name;
* `kind`: the declaration kind in the full (private) module data (`def`, `thm`, `induct`, `ctor`,
  `rec`, `opaque`, `quot`, `axiom`);
* `exportedKind`: the declaration kind in the exported `.olean` (under the module system, public
  theorems and unexposed definitions are exported as `axiom`, while exposed definitions are `def`);
* `reducibility`: for exported definitions, `"reducible"`, `"semireducible"`, `"irreducible"`,
  `"implicitReducible"`, or `"instanceReducible"` (and `""` otherwise);
* `levelParams`, `levelCount`: universe parameter names (with macro-scoped hygiene names normalized
  positionally to `u_i`) and count;
* `type`: pretty-printed Lean type for human-readable diffs;
* `kernelType`: canonical kernel-level `Expr` serialization with `Expr.mdata` stripped, `Level`
  normalized, `BinderInfo` preserved, binder display names erased, and universe parameters
  positionally normalized (`u_0`, `u_1`, ...);
* `exposedBodyHash`: for exported definitions (`exportedKind == "def"` and `kind == "def"`), a
  deterministic 128-bit hex digest of the definition's canonical body with proof subterms
  (`Meta.isProof`) erased, so proof-only refactors inside `@[expose] def`s stay invariant while
  definitional/type-alias/predicate changes are detected (empty string otherwise);
* `axioms`: sorted list of transitive axiom dependencies from `Lean.collectAxioms`.

A final summary line `{"summary": true, "modules": [...], "declarations": N, "missing": [...]}`
reports scanned and missing modules.
-/

open Lean

namespace CslibFrontierScripts.SigSnapshot

def kindOf : ConstantInfo → String
  | .defnInfo _ => "def"
  | .thmInfo _ => "thm"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "induct"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

def reducibilityToString : ReducibilityStatus → String
  | .reducible => "reducible"
  | .semireducible => "semireducible"
  | .irreducible => "irreducible"
  | .implicitReducible => "implicitReducible"
  | .instanceReducible => "instanceReducible"

def binderTag : BinderInfo → String
  | .default => "()"
  | .implicit => "{}"
  | .strictImplicit => "{{}}"
  | .instImplicit => "[]"

partial def formatLevel (lmap : Std.HashMap Name String) (u : Level) : String :=
  go u.normalize
where
  go : Level → String
    | .zero => "0"
    | .succ v => s!"(succ {go v})"
    | .max a b => s!"(max {go a} {go b})"
    | .imax a b => s!"(imax {go a} {go b})"
    | .param n => lmap.getD n n.toString
    | .mvar id => s!"?u.{id.name}"

/-- Build a map renaming each universe parameter positionally to `u_0`, `u_1`, ... -/
def levelParamMap (levelParams : List Name) : Std.HashMap Name String := Id.run do
  let mut m : Std.HashMap Name String := {}
  let mut idx := 0
  for p in levelParams do
    m := m.insert p s!"u_{idx}"
    idx := idx + 1
  return m

/-- Canonical kernel `Expr` serialization: strips `mdata` and binder display names, normalizes
universe levels, preserves `BinderInfo` and fully-qualified constant names. -/
partial def formatKernelExpr (lmap : Std.HashMap Name String) : Expr → String
  | .bvar i => s!"#{i}"
  | .fvar id => s!"(fvar {id.name})"
  | .mvar id => s!"(mvar {id.name})"
  | .sort u => s!"(sort {formatLevel lmap u})"
  | .const n us =>
    if us.isEmpty then n.toString
    else
      let ls := ",".intercalate (us.map (formatLevel lmap))
      s!"({n}.{"{"}{ls}{"}"})"
  | .app f a => s!"(app {formatKernelExpr lmap f} {formatKernelExpr lmap a})"
  | .lam _ t b bi => s!"(lam {binderTag bi} {formatKernelExpr lmap t} {formatKernelExpr lmap b})"
  | .forallE _ t b bi =>
    s!"(forall {binderTag bi} {formatKernelExpr lmap t} {formatKernelExpr lmap b})"
  | .letE _ t v b nondep =>
    let tag := if nondep then "have" else "let"
    s!"({tag} {formatKernelExpr lmap t} {formatKernelExpr lmap v} {formatKernelExpr lmap b})"
  | .lit (.natVal n) => s!"(nat {n})"
  | .lit (.strVal s) => s!"(str {repr s})"
  | .mdata _ b => formatKernelExpr lmap b
  | .proj s i b => s!"(proj {s} {i} {formatKernelExpr lmap b})"

/-- Canonical serialization of an exposed definition's body with proof subterms (`Meta.isProof`)
erased and bound variables normalized to de Bruijn indices. -/
partial def formatExposedBody (lmap : Std.HashMap Name String) (e : Expr) : MetaM String :=
  go 0 {} e
where
  go (depth : Nat) (fvars : Std.HashMap FVarId Nat) (e : Expr) : MetaM String := do
    if ← (try Meta.isProof e catch _ => pure false) then
      return "<proof>"
    match e with
    | .bvar i => return s!"#{i}"
    | .fvar id =>
      match fvars[id]? with
      | some lvl => return s!"#{depth - 1 - lvl}"
      | none => return s!"(fvar {id.name})"
    | .mvar id => return s!"(mvar {id.name})"
    | .sort u => return s!"(sort {formatLevel lmap u})"
    | .const n us =>
      if us.isEmpty then return n.toString
      else
        let ls := ",".intercalate (us.map (formatLevel lmap))
        return s!"({n}.{"{"}{ls}{"}"})"
    | .app f a => return s!"(app {← go depth fvars f} {← go depth fvars a})"
    | .lam n t b bi =>
      let ts ← go depth fvars t
      let bs ← Meta.withLocalDecl n bi t fun x =>
        go (depth + 1) (fvars.insert x.fvarId! depth) (b.instantiate1 x)
      return s!"(lam {binderTag bi} {ts} {bs})"
    | .forallE n t b bi =>
      let ts ← go depth fvars t
      let bs ← Meta.withLocalDecl n bi t fun x =>
        go (depth + 1) (fvars.insert x.fvarId! depth) (b.instantiate1 x)
      return s!"(forall {binderTag bi} {ts} {bs})"
    | .letE n t v b nondep =>
      let ts ← go depth fvars t
      let vs ← go depth fvars v
      let bs ← Meta.withLetDecl n t v fun x =>
        go (depth + 1) (fvars.insert x.fvarId! depth) (b.instantiate1 x)
      let tag := if nondep then "have" else "let"
      return s!"({tag} {ts} {vs} {bs})"
    | .lit (.natVal n) => return s!"(nat {n})"
    | .lit (.strVal s) => return s!"(str {repr s})"
    | .mdata _ b => go depth fvars b
    | .proj s i b => return s!"(proj {s} {i} {← go depth fvars b})"

private def hexChar (n : UInt64) : Char :=
  match n.toNat with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b' | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

private def toHex64 (x : UInt64) : String := Id.run do
  let mut chars : Array Char := #[]
  for i in [:16] do
    let shift : UInt64 := UInt64.ofNat ((15 - i) * 4)
    chars := chars.push (hexChar ((x >>> shift) &&& 0xf))
  return String.ofList chars.toList

/-- Deterministic 128-bit digest of a UTF-8 string using two independent FNV-1a 64-bit lanes. -/
def digest128 (s : String) : String := Id.run do
  let bytes := s.toUTF8
  let mut h1 : UInt64 := 0xcbf29ce484222325
  let mut h2 : UInt64 := 0x84222325cbf29ce4
  for b in bytes do
    let v := UInt64.ofNat b.toNat
    h1 := (h1 ^^^ v) * 0x100000001b3
    h2 := (h2 ^^^ (v ^^^ 0xa5)) * 0x100000001b3
  return toHex64 h1 ++ toHex64 h2

/-- Replace only macro-scoped universe parameters with positional `u_i` for stable display. -/
def sanitizeDisplayLevels (levelParams : List Name) (e : Expr) : Array String × Expr := Id.run do
  let mut names : Array String := #[]
  let mut subst : Array Level := #[]
  let mut idx := 0
  for p in levelParams do
    if p.hasMacroScopes then
      let clean := s!"u_{idx}"
      names := names.push clean
      subst := subst.push (Level.param (.str .anonymous clean))
    else
      names := names.push p.toString
      subst := subst.push (Level.param p)
    idx := idx + 1
  return (names, e.instantiateLevelParams levelParams subst.toList)

/-- Collapse multiline pretty-printed output to single spaces for compact JSON/Markdown diffs. -/
def singleLine (s : String) : String :=
  let parts := s.splitOn "\n" |>.map (fun line => line.trimAscii.toString)
    |>.filter (fun line => !line.isEmpty)
  " ".intercalate parts

/-- Whether an exported constant is a public user-facing declaration (not private or internal). -/
def isPublicDecl (n : Name) : Bool :=
  !isPrivateName n && !n.isInternalDetail && !n.hasMacroScopes

/-- Read `.olean` parts of a module, verifying split `module` completeness and retaining all
mapped `CompactedRegion`s while their `ModuleData` is used. -/
unsafe def readModuleParts (base : System.FilePath) :
    IO (ModuleData × ModuleData × Array CompactedRegion) := do
  let split ← (base.addExtension "private").pathExists
  let server ← (base.addExtension "server").pathExists
  unless split == server do
    throw <| IO.userError s!"incomplete split module outputs for {base}"
  let paths :=
    if !split then #[base]
    else #[base, base.addExtension "server", base.addExtension "private"]
  let parts ← readModuleDataParts paths
  let some (exportedData, _) := parts[0]?
    | throw <| IO.userError s!"cannot read {base}"
  unless exportedData.isModule == split do
    throw <| IO.userError s!"incomplete split module outputs for {base}"
  let fullIdx := if !split then 0 else 2
  let some (fullData, _) := parts[fullIdx]?
    | throw <| IO.userError s!"cannot read module data of {base}"
  return (exportedData, fullData, parts.map (·.2))

unsafe def run (libDir : System.FilePath) : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut requested : Array String := #[]
  let mut seen : Std.HashSet String := {}
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let mod := line.trimAscii.toString
    if mod.isEmpty || seen.contains mod then continue
    seen := seen.insert mod
    requested := requested.push mod
  requested := requested.qsort (· < ·)

  let mut missing : Array String := #[]
  let mut loaded : Array (String × ModuleData × ModuleData) := #[]
  let mut regions : Array CompactedRegion := #[]
  for mod in requested do
    let base := (libDir / System.FilePath.mk (mod.replace "." "/")).addExtension "olean"
    if !(← base.pathExists) then
      missing := missing.push mod
      continue
    let (exportedData, fullData, partRegions) ← readModuleParts base
    regions := regions ++ partRegions
    loaded := loaded.push (mod, exportedData, fullData)

  let mut declCount : Nat := 0
  if !loaded.isEmpty then
    initSearchPath (← findSysroot)
    searchPathRef.modify fun sp => libDir :: sp.filter (· != libDir)
    enableInitializersExecution
    let imports := loaded.map fun (mod, _, _) => ({ module := mod.toName } : Import)
    let env ← importModules imports {} (loadExts := true)
    let opts : Options := Options.empty
      |>.setBool `pp.universes false
      |>.setBool `pp.explicit false
      |>.setBool `pp.all false
    let ctx : Core.Context := { fileName := "<SigSnapshot>", fileMap := default, options := opts }
    let mut coreState : Core.State := { env }
    for (mod, exportedData, fullData) in loaded do
      let mut privKinds : Std.HashMap Name String := {}
      for c in fullData.constants do
        privKinds := privKinds.insert c.name (kindOf c)
      let pubConsts := (exportedData.constants.filter fun c => isPublicDecl c.name).qsort
        fun a b => a.name.toString < b.name.toString
      for c in pubConsts do
        let fullKind := privKinds.getD c.name (kindOf c)
        let expKind := kindOf c
        let lmap := levelParamMap c.levelParams
        let kernelType := formatKernelExpr lmap c.type
        let (displayLevels, displayExpr) := sanitizeDisplayLevels c.levelParams c.type
        let action : MetaM (String × Array String × String × String) := do
          let ppStr ← try
            let fmt ← Meta.ppExpr displayExpr
            pure (singleLine fmt.pretty)
          catch _ =>
            pure kernelType
          let axs ← Lean.collectAxioms c.name
          let axNames := (axs.map (·.toString)).qsort (· < ·)
          let redStr ←
            if expKind == "def" then
              pure (reducibilityToString (← Lean.getReducibilityStatus c.name))
            else
              pure ""
          let bodyHash ←
            match c with
            | .defnInfo v =>
              if fullKind == "def" then
                let bodyStr ← try
                  formatExposedBody lmap v.value
                catch _ =>
                  pure (formatKernelExpr lmap v.value)
                pure (digest128 bodyStr)
              else
                pure ""
            | _ => pure ""
          return (ppStr, axNames, redStr, bodyHash)
        let ((ppStr, axNames, redStr, bodyHash), nextCore) ← (action.run' {}).toIO ctx coreState
        coreState := nextCore
        declCount := declCount + 1
        stdout.putStrLn <| Json.compress <| Json.mkObj [
          ("module", toJson mod),
          ("name", toJson c.name.toString),
          ("kind", toJson fullKind),
          ("exportedKind", toJson expKind),
          ("reducibility", toJson redStr),
          ("levelParams", toJson displayLevels),
          ("levelCount", toJson c.levelParams.length),
          ("type", toJson ppStr),
          ("kernelType", toJson kernelType),
          ("exposedBodyHash", toJson bodyHash),
          ("axioms", toJson axNames)]

  stdout.putStrLn <| Json.compress <| Json.mkObj [
    ("summary", toJson true),
    ("modules", toJson (loaded.map (·.1))),
    ("declarations", toJson declCount),
    ("missing", toJson missing)]
  -- Retain mapped CompactedRegions until all expressions have been serialized.
  if regions.isEmpty then stdout.flush

end CslibFrontierScripts.SigSnapshot

unsafe def main (args : List String) : IO Unit :=
  match args with
  | [] => CslibFrontierScripts.SigSnapshot.run ".lake/build/lib/lean"
  | [libDir] =>
    if libDir.startsWith "-" then throw <| IO.userError usage
    else CslibFrontierScripts.SigSnapshot.run libDir
  | _ => throw <| IO.userError usage
where
  usage := "usage: SigSnapshot [<lib-dir>] < modules.txt"
