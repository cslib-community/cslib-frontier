/-
Copyright (c) 2026 Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Langerman
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Notation
public import CslibFrontier.Computability.Program.TailProcedure
public meta import Lean.Elab.Command

/-!
# Guarded self-tail calls on the Word RAM

`wordProcedure` lowers a two-argument procedure to structured code. Its entry guard returns
the first argument in place. The body binds one local in the probe's input register and
branches on the result of the supplied probe. Each tail call can replace one argument;
the other argument stays in its register. The generated loop uses no frame memory.

The caller supplies distinct registers for the arguments, probe input, probe result and the
constants zero and one. The probe contract specifies its result and preserves the argument,
input and constant registers.
As with `ram[]`, arithmetic must fit the word width for execution to succeed.
-/

namespace Cslib.WordRAM

open Lean

/-- Statements in tail position following the procedure entry guard. -/
declare_syntax_cat wordTail

/-- Replace the arguments and restart the current procedure. -/
scoped syntax "return " ident "(" term "," term ")" : wordTail
/-- Evaluate a named local before continuing with the rest of the body. -/
scoped syntax "let " ident " := " term ppLine wordTail : wordTail
/-- Select a tail alternative using the supplied probe. -/
scoped syntax "if " ident "(" ident ")" " then " wordTail " else " wordTail : wordTail

/-- Define a recursive natural-number function and its structured WordRAM program.
The measure must decrease at every self call by linear arithmetic. -/
scoped syntax (docComment)? "wordProcedure " ident "(" ident "," ident ")"
  " with " ident "(" ident ")" &"into" ident &"constants" ident "," ident
  &"compiling_to" ident " where " "if " ident " ≥ " ident " then " "return " ident
  ppLine wordTail " termination_by " term : command

private meta def checkName (actual expected : Ident) : MacroM Unit := do
  unless actual.getId == expected.getId do
    Macro.throwErrorAt actual s!"expected '{expected.getId}' here"

/-- Emit right-associated sequences so existing `ram[]` specifications apply definitionally. -/
private meta def prepend (ops : Array (TSyntax `wramStmt)) (rest : Term) : MacroM Term :=
  ops.foldrM (fun stmt next => `(Code.seq (ram_stmt% $stmt) $next)) rest

/-- Compile into one named register. Reject an expression requiring another temporary. -/
private meta partial def writeExpr (dst one : Ident) (inputs : Array Name) (e : Term) :
    MacroM (Array (TSyntax `wramStmt)) := do
  let readReg (s : Ident) : MacroM Unit := do
    unless inputs.contains s.getId do Macro.throwErrorAt s "unknown input register"
  match e with
  | `(($inner)) => writeExpr dst one inputs inner
  | `($s:ident) =>
    readReg s
    if dst.getId == s.getId then return #[]
    return #[← `(wramStmt| $dst:ident ← $s)]
  | `($a:ident - $b:ident) =>
    readReg a
    readReg b
    return #[← `(wramStmt| $dst:ident ← $a - $b)]
  | `($a:ident + $b:ident) =>
    readReg a
    readReg b
    return #[← `(wramStmt| $dst:ident ← $a + $b)]
  | `($a:ident + 1) =>
    readReg a
    return #[← `(wramStmt| $dst:ident ← $a + $one)]
  | `($a / 2) =>
    return (← writeExpr dst one inputs a).push (← `(wramStmt| $dst:ident ← $dst >>> $one))
  | `($a:ident + $b) =>
    readReg a
    if a.getId == dst.getId then Macro.throwErrorAt a "addition needs another temporary"
    return (← writeExpr dst one inputs b).push (← `(wramStmt| $dst:ident ← $a + $dst))
  | _ => Macro.throwErrorAt e "unsupported single-register expression"

private meta structure Convention where
  name : Ident
  x : Ident
  y : Ident
  probe : Ident
  input : Ident
  res : Ident
  zero : Ident
  one : Ident

/-- Interpret the source over naturals and lower the same syntax to register code. -/
private meta partial def lowerTail (c : Convention) (inputs : Array Name)
    (tail : TSyntax `wordTail) : MacroM (Term × Term) := do
  match tail with
  | `(wordTail| return $name:ident($p, $q)) =>
    checkName name c.name
    let left ← writeExpr c.x c.one inputs p
    let right ← writeExpr c.y c.one inputs q
    unless left.isEmpty || right.isEmpty do
      Macro.throwErrorAt q "only one argument may change at a tail call"
    let updates := left ++ right
    let code ← if let some last := updates.back? then
      prepend updates.pop (← `(ram_stmt% $last))
    else
      `(Code.skip)
    return (← `($name $(c.probe) $p $q), code)
  | `(wordTail| let $reg:ident := $value $rest:wordTail) =>
    checkName reg c.input
    if inputs.contains reg.getId then Macro.throwErrorAt reg "local register is already bound"
    let ops ← writeExpr reg c.one inputs value
    let (result, code) ← lowerTail c (inputs.push reg.getId) rest
    return (← `(let $reg := $value; $result), ← prepend ops code)
  | `(wordTail| if $probe:ident($arg) then $yes:wordTail else $no:wordTail) =>
    checkName probe c.probe
    checkName arg c.input
    unless inputs.contains arg.getId do Macro.throwErrorAt arg "probe input is uninitialized"
    let (pos, posCode) ← lowerTail c inputs yes
    let (neg, negCode) ← lowerTail c inputs no
    return (← `(if $probe $arg then $pos else $neg),
      ← `(Code.seq $probe (Code.branch (.lt $(c.zero) $(c.res)) $posCode $negCode)))
  | _ => Macro.throwUnsupported

scoped macro_rules
  | `($[$doc:docComment]? wordProcedure $name($x, $y) with $probe($input) into $res
      constants $zero, $one compiling_to $target where
      if $a ≥ $b then return $result $body:wordTail termination_by $measure) => do
    let names := [x, y, input, res, zero, one, probe, name, target].map (·.getId)
    unless names.eraseDups.length == names.length do
      Macro.throwError "procedure and register names must be distinct"
    checkName result x
    let params := #[x.getId, y.getId]
    unless params.contains a.getId && params.contains b.getId do
      Macro.throwError "entry guard must compare procedure arguments"
    let (value, code) ← lowerTail ⟨name, x, y, probe, input, res, zero, one⟩ params body
    let functional ← `($[$doc:docComment]? @[expose] def $name ($probe : ℕ → Bool) ($x $y : ℕ) :
        ℕ := if _ : $a < $b then $value else $result
      termination_by $measure
      decreasing_by all_goals omega)
    let bodyName := mkIdentFrom target (target.getId.appendAfter "Body")
    let step ← `(/-- One step preparing the arguments of the next self call. -/
      @[expose] def $bodyName {r : ℕ} ($x $y $input $res $zero $one : Fin r)
        ($probe : Code .standard r) : Code .standard r := $code)
    let machine ← `(/-- Structured WordRAM lowering of the self-tail-recursive procedure. -/
      @[expose] def $target {r : ℕ} ($x $y $input $res $zero $one : Fin r)
          ($probe : Code .standard r) : Code .standard r :=
          Code.loop (.lt $a $b) ($bodyName $x $y $input $res $zero $one $probe))
    return mkNullNode #[functional, step, machine]

end Cslib.WordRAM
