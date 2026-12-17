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

Run as `lake env lean --run scripts/SigSnapshot.lean [--exclude-lib-dir <dir>]... [<lib-dir>] <
modules.txt`, with one validated Lean module name per line on standard input. For every module
whose `.olean` exists under `<lib-dir>` (default `.lake/build/lib/lean`), this tool validates the
module name against path traversal, reads its `.olean` parts (checking split `module` completeness),
imports the present modules with `<lib-dir>` placed first on `LEAN_PATH` and any
`--exclude-lib-dir` directories stripped, and prints JSON lines:

* One record per public declaration (`!isPrivateName && !hasMacroScopes`, including user-declared
  names matching `isInternalDetail` via `declRangeExt` and exported structure defaults `._default`):
  * `module`, `name`: the declaring module and fully-qualified constant name;
  * `kind`: the declaration kind in the full (private) module data (`def`, `thm`, `induct`, `ctor`,
    `rec`, `opaque`, `quot`, `axiom`);
  * `exportedKind`: the declaration kind in the exported `.olean`;
  * `safety`: `"safe"`, `"unsafe"`, or `"partial"`;
  * `isNoncomputable`, `isMeta`, `irPhase` (`"runtime"`, `"comptime"`, `"all"`), `isProtected`,
    `isClass`;
  * `implementedBy`, `extern`: compiler replacement / extern target strings (`""` when absent);
  * `instanceAttrs`: sorted `global:<priority>` / `scoped(<ns>):<priority>` registrations from this
    module's `instanceExtension` entries;
  * `reducibility`: for `kind == "def"` (both exposed and unexposed), `"reducible"`,
    `"semireducible"`, `"irreducible"`, `"implicitReducible"`, or `"instanceReducible"` (`""`
    otherwise);
  * `levelParams`, `levelCount`: universe parameter names (with macro-scoped hygiene names
    sanitized without colliding with existing names) and count;
  * `type`: pretty-printed Lean type for human-readable diffs;
  * `kernelType`: canonical kernel-level `Expr` serialization with `Expr.mdata` stripped, universe
    parameters instantiated positionally *before* `Level.normalize`, `BinderInfo` preserved, binder
    display names erased, and transitive same-module hidden auxiliary definitions (such as `match`
    helpers, mutual auxiliaries, and classic `.olean` `private` helpers) summarized inline;
  * `exposedBodyHash`: for exposed definitions (`exportedKind == "def"` and `kind == "def"`), a
    deterministic SHA-256 hex digest of the proof-erased (`Meta.isProof`) Merkle body plus
    transitive same-module hidden auxiliary definitions (`""` otherwise);
  * `axioms`: sorted list of transitive axiom dependencies from `Lean.collectAxioms`.
* One `{"export": true, "module": ..., "alias": ..., "target": ...}` line per `export` alias in
  each module's `aliasExtension` entries.
* One `{"exportedAxiomIssue": true, "module": ..., "name": ..., "axioms": [...]}` line for any
  exported non-private non-public constant whose transitive axioms contain a non-standard axiom.
* A final summary line `{"summary": true, "modules": [...], "declarations": N, "exports": E,
  "exportedAxiomIssues": A, "missing": [...]}`.

Security note: `enableInitializersExecution` with `loadExts := true` executes module initializers
from inspected `.olean` artifacts; inspect only trusted or sandboxed build outputs.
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

def safetyOf : ConstantInfo → String
  | .defnInfo v =>
    match v.safety with
    | .unsafe => "unsafe"
    | .safe => "safe"
    | .partial => "partial"
  | .axiomInfo v => if v.isUnsafe then "unsafe" else "safe"
  | .opaqueInfo v => if v.isUnsafe then "unsafe" else "safe"
  | .inductInfo v => if v.isUnsafe then "unsafe" else "safe"
  | .ctorInfo v => if v.isUnsafe then "unsafe" else "safe"
  | .recInfo v => if v.isUnsafe then "unsafe" else "safe"
  | .thmInfo _ => "safe"
  | .quotInfo _ => "safe"

def phaseToString : IRPhases → String
  | .runtime => "runtime"
  | .comptime => "comptime"
  | .all => "all"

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

def formatExternEntry : ExternEntry → String
  | .adhoc backend => s!"adhoc({backend})"
  | .inline backend pat => s!"inline({backend},{repr pat})"
  | .standard backend fn => s!"standard({backend},{repr fn})"
  | .opaque => "opaque"

def formatExternData (d : ExternAttrData) : String :=
  ",".intercalate (d.entries.map formatExternEntry)

def standardAxioms : NameSet :=
  ({} : NameSet).insert ``propext |>.insert ``Classical.choice |>.insert ``Quot.sound

private def unionNameSet (a b : NameSet) : NameSet :=
  if a.isEmpty then b
  else if b.isEmpty then a
  else b.foldl (fun acc n => acc.insert n) a

/-- Positional synthetic universe parameters sorted by index before `Level.normalize`. -/
def positionalLevels (levelParams : List Name) : List Level :=
  (levelParams.length.fold (fun i _ acc => acc.push (Level.param (.num `_sig_u i))) #[]).toList

/-- Instantiate universe parameters positionally first, then normalize and format canonically. -/
partial def formatLevel (levelParams : List Name) (levelSubst : List Level) (u : Level) : String :=
  go (u.instantiateParams levelParams levelSubst).normalize
where
  go : Level → String
    | .zero => "0"
    | .succ v => s!"(succ {go v})"
    | .max a b => s!"(max {go a} {go b})"
    | .imax a b => s!"(imax {go a} {go b})"
    | .param (.num `_sig_u i) => s!"u_{i}"
    | .param n => n.toString
    | .mvar id => s!"?u.{id.name}"

-- FIPS 180-4 SHA-256 over UTF-8 strings.

private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

private def hexChar (n : UInt32) : Char :=
  match n.toNat with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b' | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

private def toHex32 (x : UInt32) : String := Id.run do
  let mut chars : Array Char := Array.mkEmpty 8
  for i in [:8] do
    let shift : UInt32 := UInt32.ofNat ((7 - i) * 4)
    chars := chars.push (hexChar ((x >>> shift) &&& 0xf))
  return String.ofList chars.toList

/-- Collision-resistant SHA-256 hex digest (FIPS 180-4) of a UTF-8 string. -/
def sha256 (s : String) : String := Id.run do
  let input := s.toUTF8
  let bitLen : UInt64 := UInt64.ofNat input.size * 8
  let padZero := (119 - (input.size % 64)) % 64
  let total := input.size + 1 + padZero + 8
  let mut msg : ByteArray := ByteArray.emptyWithCapacity total
  msg := msg ++ input
  msg := msg.push 0x80
  for _ in [:padZero] do
    msg := msg.push 0x00
  for i in [:8] do
    let shift : UInt64 := UInt64.ofNat ((7 - i) * 8)
    msg := msg.push (UInt8.ofNat ((bitLen >>> shift) &&& 0xff).toNat)
  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19
  let blocks := msg.size / 64
  let mut w : Array UInt32 := Array.replicate 64 0
  for bi in [:blocks] do
    let off := bi * 64
    for i in [:16] do
      let j := off + i * 4
      let word :=
        (UInt32.ofNat msg[j]!.toNat <<< 24) |||
        (UInt32.ofNat msg[j + 1]!.toNat <<< 16) |||
        (UInt32.ofNat msg[j + 2]!.toNat <<< 8) |||
        UInt32.ofNat msg[j + 3]!.toNat
      w := w.set! i word
    for i in [16:64] do
      let w15 := w[i - 15]!
      let w2 := w[i - 2]!
      let s0 := rotr32 w15 7 ^^^ rotr32 w15 18 ^^^ (w15 >>> 3)
      let s1 := rotr32 w2 17 ^^^ rotr32 w2 19 ^^^ (w2 >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
    let mut a := h0; let mut b := h1; let mut c := h2; let mut d := h3
    let mut e := h4; let mut f := h5; let mut g := h6; let mut h := h7
    for i in [:64] do
      let s1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let temp1 := h + s1 + ch + sha256K[i]! + w[i]!
      let s0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let temp2 := s0 + maj
      h := g; g := f; f := e; e := d + temp1
      d := c; c := b; b := a; a := temp1 + temp2
    h0 := h0 + a; h1 := h1 + b; h2 := h2 + c; h3 := h3 + d
    h4 := h4 + e; h5 := h5 + f; h6 := h6 + g; h7 := h7 + h
  return toHex32 h0 ++ toHex32 h1 ++ toHex32 h2 ++ toHex32 h3 ++
         toHex32 h4 ++ toHex32 h5 ++ toHex32 h6 ++ toHex32 h7

/-- Pointer-memoized canonical kernel `Expr` serialization: strips `mdata` and binder display names,
normalizes universe parameters positionally before `Level.normalize`, preserves `BinderInfo` and
fully-qualified constants, and collects referenced hidden auxiliary constants. -/
unsafe def formatKernelExpr (isHiddenAux : Name → Bool)
    (levelParams : List Name) (levelSubst : List Level) (e : Expr) : String × NameSet :=
  (go e).run' {}
where
  go (e : Expr) : StateM (Std.HashMap USize (String × NameSet)) (String × NameSet) := do
    let key := ptrAddrUnsafe e
    if let some cached := (← get)[key]? then
      return cached
    let res ← match e with
      | .bvar i => pure (s!"#{i}", {})
      | .fvar id => pure (s!"(fvar {id.name})", {})
      | .mvar id => pure (s!"(mvar {id.name})", {})
      | .sort u => pure (s!"(sort {formatLevel levelParams levelSubst u})", {})
      | .const n us =>
        let s :=
          if us.isEmpty then n.toString
          else
            let ls := ",".intercalate (us.map (formatLevel levelParams levelSubst))
            s!"({n}.{"{"}{ls}{"}"})"
        let refs := if isHiddenAux n then ({} : NameSet).insert n else {}
        pure (s, refs)
      | .app f a => do
        let (sf, rf) ← go f
        let (sa, ra) ← go a
        pure (s!"(app {sf} {sa})", unionNameSet rf ra)
      | .lam _ t b bi => do
        let (st, rt) ← go t
        let (sb, rb) ← go b
        pure (s!"(lam {binderTag bi} {st} {sb})", unionNameSet rt rb)
      | .forallE _ t b bi => do
        let (st, rt) ← go t
        let (sb, rb) ← go b
        pure (s!"(forall {binderTag bi} {st} {sb})", unionNameSet rt rb)
      | .letE _ t v b nondep => do
        let (st, rt) ← go t
        let (sv, rv) ← go v
        let (sb, rb) ← go b
        let tag := if nondep then "have" else "let"
        pure (s!"({tag} {st} {sv} {sb})", unionNameSet (unionNameSet rt rv) rb)
      | .lit (.natVal n) => pure (s!"(nat {n})", {})
      | .lit (.strVal s) => pure (s!"(str {repr s})", {})
      | .mdata _ b => go b
      | .proj s i b => do
        let (sb, rb) ← go b
        pure (s!"(proj {s} {i} {sb})", rb)
    modify (·.insert key res)
    return res

private def isProofChecked (e : Expr) : MetaM Bool := do
  try
    Meta.isProof e
  catch ex =>
    if ex.isInterrupt || ex.isRuntime then
      throw ex
    return false

/-- Proof-erased Merkle SHA-256 hash of an exposed definition's body, memoizing closed shared
subterms by pointer address and collecting referenced hidden auxiliary constants outside proofs. -/
unsafe def hashExposedExpr (isHiddenAux : Name → Bool)
    (levelParams : List Name) (levelSubst : List Level) (e : Expr) :
    MetaM (String × NameSet) := do
  let memoRef ← IO.mkRef ({} : Std.HashMap USize (String × NameSet))
  let rec go (depth : Nat) (fvars : Std.HashMap FVarId Nat) (e : Expr) :
      MetaM (String × NameSet) := do
    let canMemo := !e.hasLooseBVars && !e.hasFVar
    if canMemo then
      if let some cached := (← memoRef.get)[ptrAddrUnsafe e]? then
        return cached
    let res ← do
      if ← isProofChecked e then
        pure ("<proof>", {})
      else
        match e with
        | .bvar i => pure (s!"(bvar {i})", {})
        | .fvar id =>
          match fvars[id]? with
          | some lvl => pure (s!"(bvar {depth - 1 - lvl})", {})
          | none => pure (s!"(fvar {id.name})", {})
        | .mvar id => pure (s!"(mvar {id.name})", {})
        | .sort u => pure (s!"(sort {formatLevel levelParams levelSubst u})", {})
        | .const n us =>
          let s :=
            if us.isEmpty then s!"(const {n})"
            else
              let ls := ",".intercalate (us.map (formatLevel levelParams levelSubst))
              s!"(const {n} {ls})"
          let refs := if isHiddenAux n then ({} : NameSet).insert n else {}
          pure (s, refs)
        | .app f a =>
          let (hf, rf) ← go depth fvars f
          let (ha, ra) ← go depth fvars a
          pure (sha256 s!"(app {hf} {ha})", unionNameSet rf ra)
        | .lam n t b bi =>
          let (ht, rt) ← go depth fvars t
          let (hb, rb) ← Meta.withLocalDecl n bi t fun x =>
            go (depth + 1) (fvars.insert x.fvarId! depth) (b.instantiate1 x)
          pure (sha256 s!"(lam {binderTag bi} {ht} {hb})", unionNameSet rt rb)
        | .forallE n t b bi =>
          let (ht, rt) ← go depth fvars t
          let (hb, rb) ← Meta.withLocalDecl n bi t fun x =>
            go (depth + 1) (fvars.insert x.fvarId! depth) (b.instantiate1 x)
          pure (sha256 s!"(forall {binderTag bi} {ht} {hb})", unionNameSet rt rb)
        | .letE n t v b nondep =>
          let (ht, rt) ← go depth fvars t
          let (hv, rv) ← go depth fvars v
          let (hb, rb) ← Meta.withLetDecl n t v (nondep := nondep) fun x =>
            go (depth + 1) (fvars.insert x.fvarId! depth) (b.instantiate1 x)
          let tag := if nondep then "have" else "let"
          pure (sha256 s!"({tag} {ht} {hv} {hb})", unionNameSet (unionNameSet rt rv) rb)
        | .lit (.natVal n) => pure (s!"(nat {n})", {})
        | .lit (.strVal s) => pure (sha256 s!"(str {repr s})", {})
        | .mdata _ b => go depth fvars b
        | .proj s i b =>
          let (hb, rb) ← go depth fvars b
          pure (sha256 s!"(proj {s} {i} {hb})", rb)
    if canMemo then
      memoRef.modify (·.insert (ptrAddrUnsafe e) res)
    return res
  let (h, refs) ← go 0 {} e
  return (sha256 h, refs)

/-- Transitive canonical summary of same-module hidden auxiliary constants referenced from a type
or exposed body, with per-module memoization and cycle handling. -/
unsafe def formatAuxClosure
    (exportedMap : Std.HashMap Name ConstantInfo)
    (fullMap : Std.HashMap Name ConstantInfo)
    (isHiddenAux : Name → Bool)
    (auxCacheRef : IO.Ref (Std.HashMap Name (String × NameSet)))
    (seedRefs : NameSet) : MetaM String := do
  if seedRefs.isEmpty then
    return ""
  let mut queue : Array Name := seedRefs.toArray.filter isHiddenAux
  let mut visited : NameSet := {}
  let mut entries : Array (String × String) := #[]
  while !queue.isEmpty do
    let n := queue.back!
    queue := queue.pop
    if visited.contains n then
      continue
    visited := visited.insert n
    let some aux := exportedMap[n]? | continue
    let (entry, nextRefs) ←
      match (← auxCacheRef.get)[n]? with
      | some cached => pure cached
      | none =>
        let auxFull := fullMap.getD n aux
        let auxSubst := positionalLevels aux.levelParams
        let (auxTypeStr, auxTypeRefs) :=
          formatKernelExpr isHiddenAux aux.levelParams auxSubst aux.type
        let auxTypeDigest := sha256 auxTypeStr
        let (entry, refs) ←
          match aux with
          | .defnInfo v =>
            let (bodyDigest, bodyRefs) ←
              hashExposedExpr isHiddenAux aux.levelParams auxSubst v.value
            let line :=
              s!"(aux {n} {kindOf auxFull} {kindOf aux} {safetyOf auxFull} " ++
              s!"{aux.levelParams.length} {auxTypeDigest} {bodyDigest})"
            pure (line, unionNameSet auxTypeRefs bodyRefs)
          | _ =>
            let line :=
              s!"(aux {n} {kindOf auxFull} {kindOf aux} {safetyOf auxFull} " ++
              s!"{aux.levelParams.length} {auxTypeDigest})"
            pure (line, auxTypeRefs)
        auxCacheRef.modify (·.insert n (entry, refs))
        pure (entry, refs)
    entries := entries.push (n.toString, entry)
    for r in nextRefs.toArray do
      if isHiddenAux r && !visited.contains r then
        queue := queue.push r
  if entries.isEmpty then
    return ""
  let sorted := entries.qsort fun a b => a.1 < b.1
  return " ".intercalate (sorted.map (·.2) |>.toList)

/-- Replace only macro-scoped universe parameters with fresh `u_i` names that do not collide with
existing non-macro-scoped parameter names. -/
def sanitizeDisplayLevels (levelParams : List Name) (e : Expr) : Array String × Expr := Id.run do
  let mut used : Std.HashSet String := {}
  for p in levelParams do
    if !p.hasMacroScopes then
      used := used.insert p.toString
  let mut names : Array String := #[]
  let mut subst : Array Level := #[]
  let mut nextIdx := 0
  for p in levelParams do
    if p.hasMacroScopes then
      while used.contains s!"u_{nextIdx}" do
        nextIdx := nextIdx + 1
      let clean := s!"u_{nextIdx}"
      used := used.insert clean
      nextIdx := nextIdx + 1
      names := names.push clean
      subst := subst.push (Level.param (.str .anonymous clean))
    else
      names := names.push p.toString
      subst := subst.push (Level.param p)
  return (names, e.instantiateLevelParams levelParams subst.toList)

/-- Collapse multiline pretty-printed output to single spaces for compact JSON/Markdown diffs. -/
def singleLine (s : String) : String :=
  let parts := s.splitOn "\n" |>.map (fun line => line.trimAscii.toString)
    |>.filter (fun line => !line.isEmpty)
  " ".intercalate parts

def isStructDefault (n : Name) : Bool :=
  match n with
  | .str _ "_default" => true
  | _ => false

/-- Whether an exported constant is a public declaration tracked as a top-level API item:
not private, not macro-scoped, and either not `isInternalDetail`, a structure field default
(`._default`), or a user-written declaration recorded in `declRangeExt`. -/
def isPublicDecl (rangeNames : NameSet) (n : Name) : Bool :=
  !isPrivateName n && !n.hasMacroScopes &&
    (!n.isInternalDetail || isStructDefault n || rangeNames.contains n)

/-- Collect names with source declaration ranges from `.olean` / `.olean.server` entries. -/
unsafe def declRangeNames (entries : Array (Name × Array EnvExtensionEntry)) : NameSet := Id.run do
  let mut s : NameSet := {}
  for (ext, es) in entries do
    if ext == `Lean.declRangeExt then
      for e in es do
        let (n, _) := (unsafeCast e : Name × DeclarationRanges)
        s := s.insert n
  return s

private def isValidModSegment (seg : String) : Bool :=
  !seg.isEmpty && seg != "." && seg != ".." && !seg.startsWith "-" &&
  seg.all fun c => c != '/' && c != '\\' && c != '\x00' && !c.isWhitespace

/-- Validate a dotted Lean module name and split it into safe relative path segments. -/
def validateModuleSegments (mod : String) : IO (List String) := do
  if mod.isEmpty || mod.startsWith "-" || mod.startsWith "." || mod.endsWith "." then
    throw <| IO.userError s!"invalid module name: {mod}"
  let segs := mod.splitOn "."
  if segs.isEmpty || !segs.all isValidModSegment then
    throw <| IO.userError s!"invalid module name: {mod}"
  return segs

/-- Resolve `<libDir>/<seg1>/.../<segN>.olean` strictly under `libDir`. -/
def moduleOleanPath (libDir : System.FilePath) (segs : List String) : System.FilePath :=
  let rel := segs.foldl (fun acc seg => acc / System.FilePath.mk seg) libDir
  rel.addExtension "olean"

/-- Read `.olean` parts of a module, verifying split `module` completeness and retaining all
mapped `CompactedRegion`s while their `ModuleData` is used. -/
unsafe def readModuleParts (base : System.FilePath) :
    IO (ModuleData × ModuleData × ModuleData × Bool × Array CompactedRegion) := do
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
  let srvIdx := if !split then 0 else 1
  let fullIdx := if !split then 0 else 2
  let some (serverData, _) := parts[srvIdx]?
    | throw <| IO.userError s!"cannot read server module data of {base}"
  let some (fullData, _) := parts[fullIdx]?
    | throw <| IO.userError s!"cannot read module data of {base}"
  return (exportedData, serverData, fullData, split, parts.map (·.2))

private def canonicalPath (p : System.FilePath) : IO System.FilePath := do
  try
    IO.FS.realPath p
  catch _ =>
    return p.normalize

private def moduleInstanceMap (env : Environment) (modName : Name) :
    Std.HashMap Name (Array String) := Id.run do
  let mut byDecl : Std.HashMap Name (Array String) := {}
  if let some modIdx := env.getModuleIdx? modName then
    let entries := Meta.instanceExtension.ext.getModuleEntries env modIdx
    for entry in entries do
      let (tag, ie) :=
        match entry with
        | .global ie => (s!"global:{ie.priority}", ie)
        | .scoped ns ie => (s!"scoped({ns}):{ie.priority}", ie)
      if let some n := ie.globalName? then
        let cur := byDecl.getD n #[]
        if !cur.contains tag then
          byDecl := byDecl.insert n (cur.push tag)
  return byDecl

private def moduleExports (env : Environment) (modName : Name) :
    Array (String × String) := Id.run do
  let mut out : Array (String × String) := #[]
  if let some modIdx := env.getModuleIdx? modName then
    for (a, b) in Lean.aliasExtension.getModuleEntries env modIdx do
      if !isPrivateName a && !isPrivateName b then
        out := out.push (a.toString, b.toString)
  return out.qsort fun x y => x.1 < y.1 || (x.1 == y.1 && x.2 < y.2)

unsafe def run (libDir : System.FilePath) (excludeDirs : Array System.FilePath) : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut requested : Array (String × List String) := #[]
  let mut seen : Std.HashSet String := {}
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let mod := line.trimAscii.toString
    if mod.isEmpty || seen.contains mod then continue
    let segs ← validateModuleSegments mod
    seen := seen.insert mod
    requested := requested.push (mod, segs)
  requested := requested.qsort fun a b => a.1 < b.1

  let mut missing : Array String := #[]
  let mut loaded : Array (String × ModuleData × ModuleData × NameSet) := #[]
  let mut regions : Array CompactedRegion := #[]
  for (mod, segs) in requested do
    let base := moduleOleanPath libDir segs
    if !(← base.pathExists) then
      missing := missing.push mod
      continue
    let (exportedData, serverData, fullData, split, partRegions) ← readModuleParts base
    let rangeEntries :=
      if split then exportedData.entries ++ serverData.entries else exportedData.entries
    let rangeNames := declRangeNames rangeEntries
    regions := regions ++ partRegions
    loaded := loaded.push (mod, exportedData, fullData, rangeNames)

  let mut declCount : Nat := 0
  let mut exportCount : Nat := 0
  let mut extraAxCount : Nat := 0
  if !loaded.isEmpty then
    let libDirReal ← canonicalPath libDir
    let mut excludedReals : Std.HashSet String := {}
    excludedReals := excludedReals.insert libDirReal.toString
    for exDir in excludeDirs do
      let exReal ← canonicalPath exDir
      excludedReals := excludedReals.insert exReal.toString
    initSearchPath (← findSysroot)
    let curPath ← searchPathRef.get
    let mut filtered : List System.FilePath := []
    for sp in curPath do
      let spReal ← canonicalPath sp
      if !excludedReals.contains spReal.toString then
        filtered := filtered ++ [sp]
    searchPathRef.set (libDir :: filtered)
    enableInitializersExecution
    let imports := loaded.map fun (mod, _, _, _) => ({ module := mod.toName } : Import)
    let allModule := loaded.all fun (_, expData, _, _) => expData.isModule
    let importLevel : OLeanLevel := if allModule then .exported else .private
    let env ← importModules imports {} (loadExts := true) (level := importLevel)
    let opts : Options := Options.empty
      |>.setBool `pp.universes false
      |>.setBool `pp.explicit false
      |>.setBool `pp.all false
    let ctx : Core.Context := {
      fileName := "<SigSnapshot>",
      fileMap := default,
      options := opts,
      maxHeartbeats := 0
    }
    let mut coreState : Core.State := { env }
    for (mod, exportedData, fullData, rangeNames) in loaded do
      let mut exportedMap : Std.HashMap Name ConstantInfo := {}
      for c in exportedData.constants do
        exportedMap := exportedMap.insert c.name c
      let mut fullMap : Std.HashMap Name ConstantInfo := {}
      for c in fullData.constants do
        fullMap := fullMap.insert c.name c
      let pubConsts := (exportedData.constants.filter fun c => isPublicDecl rangeNames c.name).qsort
        fun a b => a.name.toString < b.name.toString
      let mut pubSet : NameSet := {}
      for c in pubConsts do
        pubSet := pubSet.insert c.name
      let isHiddenAux : Name → Bool := fun n => exportedMap.contains n && !pubSet.contains n
      let auxCacheRef ← IO.mkRef ({} : Std.HashMap Name (String × NameSet))
      let instByDecl := moduleInstanceMap env mod.toName
      for c in pubConsts do
        let fullConst := fullMap.getD c.name c
        let fullKind := kindOf fullConst
        let expKind := kindOf c
        let safety :=
          let s := safetyOf fullConst
          if s == "safe" && c.isUnsafe then "unsafe" else s
        let isNoncomp := Lean.isNoncomputable env c.name
        let isMetaFlag := Lean.isMarkedMeta env c.name
        let irPhase := phaseToString (Lean.getIRPhases env c.name)
        let isProt := Lean.isProtected env c.name
        let isCls := Lean.isClass env c.name
        let implBy := (Lean.Compiler.getImplementedBy? env c.name).map (·.toString) |>.getD ""
        let extStr := (Lean.getExternAttrData? env c.name).map formatExternData |>.getD ""
        let instAttrs := (instByDecl.getD c.name #[]).qsort (· < ·)
        let levelSubst := positionalLevels c.levelParams
        let (rawKernelType, typeRefs) :=
          formatKernelExpr isHiddenAux c.levelParams levelSubst c.type
        let (displayLevels, displayExpr) := sanitizeDisplayLevels c.levelParams c.type
        let action : MetaM (String × String × Array String × String × String) := do
          let typeAux ← formatAuxClosure exportedMap fullMap isHiddenAux auxCacheRef typeRefs
          let kernelType :=
            if typeAux.isEmpty then rawKernelType else s!"{rawKernelType} [aux: {typeAux}]"
          let ppStr ← try
            let fmt ← Meta.ppExpr displayExpr
            pure (singleLine fmt.pretty)
          catch ex =>
            if ex.isInterrupt || ex.isRuntime then
              throw ex
            pure kernelType
          let axs ← Lean.collectAxioms c.name
          let axNames := (axs.map (·.toString)).qsort (· < ·)
          let redStr ←
            if fullKind == "def" then
              pure (reducibilityToString (← Lean.getReducibilityStatus c.name))
            else
              pure ""
          let bodyHash ←
            match c with
            | .defnInfo v =>
              if fullKind == "def" then
                let (bodyDigest, bodyRefs) ←
                  hashExposedExpr isHiddenAux c.levelParams levelSubst v.value
                let bodyAux ← formatAuxClosure exportedMap fullMap isHiddenAux auxCacheRef bodyRefs
                let payload :=
                  if bodyAux.isEmpty then bodyDigest else s!"{bodyDigest} [aux: {bodyAux}]"
                pure (sha256 payload)
              else
                pure ""
            | _ => pure ""
          return (kernelType, ppStr, axNames, redStr, bodyHash)
        let ((kernelType, ppStr, axNames, redStr, bodyHash), nextCore) ←
          (action.run' {}).toIO ctx coreState
        coreState := nextCore
        declCount := declCount + 1
        stdout.putStrLn <| Json.compress <| Json.mkObj [
          ("module", toJson mod),
          ("name", toJson c.name.toString),
          ("kind", toJson fullKind),
          ("exportedKind", toJson expKind),
          ("safety", toJson safety),
          ("isNoncomputable", toJson isNoncomp),
          ("isMeta", toJson isMetaFlag),
          ("irPhase", toJson irPhase),
          ("reducibility", toJson redStr),
          ("isProtected", toJson isProt),
          ("isClass", toJson isCls),
          ("implementedBy", toJson implBy),
          ("extern", toJson extStr),
          ("instanceAttrs", toJson instAttrs),
          ("levelParams", toJson displayLevels),
          ("levelCount", toJson c.levelParams.length),
          ("type", toJson ppStr),
          ("kernelType", toJson kernelType),
          ("exposedBodyHash", toJson bodyHash),
          ("axioms", toJson axNames)]

      for (aliasName, targetName) in moduleExports env mod.toName do
        exportCount := exportCount + 1
        stdout.putStrLn <| Json.compress <| Json.mkObj [
          ("export", toJson true),
          ("module", toJson mod),
          ("alias", toJson aliasName),
          ("target", toJson targetName)]

      -- Audit axioms across remaining exported non-private constants so internal-named or
      -- macro-scoped exported declarations cannot smuggle `sorryAx` or custom axioms.
      let extraExported := (exportedData.constants.filter fun c =>
        !pubSet.contains c.name && !isPrivateName c.name).qsort
        fun a b => a.name.toString < b.name.toString
      for c in extraExported do
        let act : CoreM (Array Name) := Lean.collectAxioms c.name
        let (axs, nextCore) ← act.toIO ctx coreState
        coreState := nextCore
        if axs.any fun ax => !standardAxioms.contains ax then
          let axNames := (axs.map (·.toString)).qsort (· < ·)
          extraAxCount := extraAxCount + 1
          stdout.putStrLn <| Json.compress <| Json.mkObj [
            ("exportedAxiomIssue", toJson true),
            ("module", toJson mod),
            ("name", toJson c.name.toString),
            ("axioms", toJson axNames)]

  stdout.putStrLn <| Json.compress <| Json.mkObj [
    ("summary", toJson true),
    ("modules", toJson (loaded.map (·.1))),
    ("declarations", toJson declCount),
    ("exports", toJson exportCount),
    ("exportedAxiomIssues", toJson extraAxCount),
    ("missing", toJson missing)]
  -- Retain mapped CompactedRegions until all expressions have been serialized.
  if regions.isEmpty then stdout.flush

end CslibFrontierScripts.SigSnapshot

private def parseArgs :
    List String → Array System.FilePath → Option System.FilePath →
    Except String (System.FilePath × Array System.FilePath)
  | [], excludes, lib? =>
    .ok (lib?.getD ".lake/build/lib/lean", excludes)
  | "--exclude-lib-dir" :: dir :: rest, excludes, lib? =>
    parseArgs rest (excludes.push dir) lib?
  | "--exclude-lib-dir" :: [], _, _ =>
    .error "missing argument for --exclude-lib-dir"
  | arg :: rest, excludes, lib? =>
    if arg.startsWith "-" then
      .error s!"unknown option: {arg}"
    else if lib?.isSome then
      .error s!"unexpected extra argument: {arg}"
    else
      parseArgs rest excludes (some arg)

unsafe def main (args : List String) : IO Unit :=
  match parseArgs args #[] none with
  | .ok (libDir, excludes) => CslibFrontierScripts.SigSnapshot.run libDir excludes
  | .error msg =>
    throw <| IO.userError
      s!"{msg}\nusage: SigSnapshot [--exclude-lib-dir <dir>]... [<lib-dir>] < modules.txt"
