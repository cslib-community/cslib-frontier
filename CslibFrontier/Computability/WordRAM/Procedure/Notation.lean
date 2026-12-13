/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Notation
public import CslibFrontier.Computability.WordRAM.Procedure.Syntax

/-!
# Writing recursive word-RAM procedures

Open `Cslib.WordRAM` to use `proc[ … ]`. An ordinary `ram` statement runs before the rest of the
body. A `call [ … ]; …` saves the selected registers, runs the bracketed argument preparation,
enters the same procedure, and resumes at the following statement. `recur [ … ]` prepares
arguments and transfers directly to entry. Omit the argument block when registers already hold
the inputs. `return` ends the current call. Each branch ends in a return or tail call.

## Main definitions

* `proc[ … ]` constructs a `Procedure.Body` from ordinary RAM statements, branches, `call`,
  `recur` and `return`.
-/

public section

namespace Cslib.WordRAM

/-- A sequence ending in return, tail call, or conditionally chosen terminal bodies. -/
declare_syntax_cat wramProcBody (behavior := both)

/-- Return from this invocation, resuming the most recent pending caller. -/
scoped syntax "return" : wramProcBody
/-- Tail-call the procedure with its current registers. -/
scoped syntax &"recur" : wramProcBody
/-- Prepare the arguments and tail-call the procedure in the current frame. -/
scoped syntax &"recur" ppSpace wramBlock : wramProcBody
/-- Call with the current registers, then execute the continuation. -/
scoped syntax &"call" "; " wramProcBody : wramProcBody
/-- Save the caller's register bank before preparing the arguments and calling. -/
scoped syntax &"call" ppSpace wramBlock "; " wramProcBody : wramProcBody
/-- Execute a structured RAM statement and continue in the same invocation. -/
scoped syntax wramStmt "; " wramProcBody : wramProcBody
/-- Select a procedure body by testing two registers for equality. -/
scoped syntax "if " ident " = " ident " then " "[" wramProcBody "]" " else " "[" wramProcBody "]" :
  wramProcBody
/-- Select a procedure body by comparing the values of two registers. -/
scoped syntax "if " ident " < " ident " then " "[" wramProcBody "]" " else " "[" wramProcBody "]" :
  wramProcBody

/-- A self-recursive procedure using the standard `ram` instruction notation. -/
scoped syntax "proc[" wramProcBody "]" : term

scoped macro_rules
  | `(proc[ return ]) => `(Procedure.Body.ret)
  | `(proc[ recur ]) => `(Procedure.Body.tail)
  | `(proc[ recur $prep:wramBlock ]) => `(Procedure.Body.exec (ram_block% $prep) .tail)
  | `(proc[ call; $next:wramProcBody ]) => `(Procedure.Body.call .skip (proc[ $next ]))
  | `(proc[ call $prep:wramBlock; $next:wramProcBody ]) =>
    `(Procedure.Body.call (ram_block% $prep) (proc[ $next ]))
  | `(proc[ $s:wramStmt; $next:wramProcBody ]) =>
    `(Procedure.Body.exec (ram_stmt% $s) (proc[ $next ]))
  | `(proc[ if $i:ident = $j:ident then [$yes:wramProcBody] else [$no:wramProcBody] ]) =>
    `(Procedure.Body.branch (.eq $i $j) (proc[ $yes ]) (proc[ $no ]))
  | `(proc[ if $i:ident < $j:ident then [$yes:wramProcBody] else [$no:wramProcBody] ]) =>
    `(Procedure.Body.branch (.lt $i $j) (proc[ $yes ]) (proc[ $no ]))

end Cslib.WordRAM
