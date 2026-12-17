/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

-- upstream: local-only (result registry export tooling)
import CslibFrontierResults.Registry

/-!
# Export records stored by the compiled canonical Lean registry

Prints the combined `CslibFrontierResults` inventory as single-line JSON (schema version 1),
including resolved theorem and corollary names, originality flags, explicit review provenance,
and declaring registry file/line positions.

Because `CslibFrontierResults` is built from a Lake `.submodules` glob without a checked-in
aggregator barrel, this exporter discovers all `.lean` modules under `CslibFrontierResults/`
relative to the workspace root (or `--src-dir DIR`) in deterministic sorted order and imports
their compiled `.olean` outputs directly.
-/

open Lean CslibFrontierResults

private def isIdentPart (s : String) : Bool :=
  !s.isEmpty && s.toList.all fun c => c.isAlphanum || c == '_'

private partial def discoverLeanModules (dir : System.FilePath) (prefixParts : List String)
    (acc : Array Name := #[]) : IO (Array Name) := do
  unless ← dir.isDir do return acc
  let mut out := acc
  for entry in ← dir.readDir do
    let name := entry.fileName
    let p := entry.path
    if ← p.isDir then
      if isIdentPart name then
        out ← discoverLeanModules p (prefixParts ++ [name]) out
    else if name.endsWith ".lean" then
      let stem := (name.dropEnd 5).toString
      if isIdentPart stem then
        let modName := (prefixParts ++ [stem]).foldl (init := Name.anonymous) Name.str
        out := out.push modName
  return out

private def parseArgs (args : List String) : IO (Bool × System.FilePath) := do
  let rec go (pretty : Bool) (srcDir : System.FilePath) : List String → IO (Bool × System.FilePath)
    | [] => pure (pretty, srcDir)
    | "--pretty" :: rest => go true srcDir rest
    | "--src-dir" :: dir :: rest => go pretty dir rest
    | arg :: _ => throw <| IO.userError s!"unknown argument: {arg}"
  go false "." args

unsafe def main (args : List String) : IO Unit := do
  let (pretty, srcDir) ← parseArgs args
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let resultsDir := srcDir / "CslibFrontierResults"
  let mods := (← discoverLeanModules resultsDir ["CslibFrontierResults"]).qsort Name.lt
  if mods.isEmpty then
    throw <| IO.userError s!"no Lean modules found under {resultsDir}"
  let imports := mods.map fun m => ({ module := m } : Import)
  let env ← importModules imports {} (loadExts := true)
  let records := entries.getState env
  let payload := Json.mkObj [
    ("schema_version", toJson (1 : Nat)),
    ("results", Json.arr (records.map Entry.json))]
  IO.println (if pretty then payload.pretty else payload.compress)
