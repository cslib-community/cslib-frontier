/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.RegisterFrame
public import CslibFrontier.Computability.WordRAM.SymbolicExec
public meta import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame.Scan
public meta import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame.Engine

/-!
# Register facts across calls

A proof about a word-RAM program that calls subprograms carries the registers it still needs across
each call: the specification of a call gives its result state `y` and a *frame*, a statement
`∀ i, i ≠ r → … → y.regs i = x.regs i` of the registers the call leaves alone, and the proof needs
`y.regs a = v` for every register `a` the next call reads.

`regs_frame` proves these facts from the hypotheses, without naming them, including across renamed
register banks (`Data.comap`, `Data.extend`) and framed calls (`Data.havoc`). `wram_exec *` and
`wram_simp *` use the same context scanner to supply register, frame, and memory-equality rewrites
automatically during symbolic execution.

Implementation internals live in `Frame.Scan` and `Frame.Engine` (loaded via `public meta import`
to keep metaprogramming internals out of non-meta kernel interfaces).

## Main definitions

* `regs_frame`: prove register equations, conjunctions / `Prop`-valued structures of them, or
  frames from local hypotheses and `Exec`/`ExecWithin.regs_eq`.
* `wram_exec *`, `wram_simp *`: symbolic execution and read simplification automatically resolving
  register equations, frames, bank views, and `y.mem = x.mem` chains from the local context.
-/

public section

namespace Cslib.WordRAM

/-- `wram_exec *` executes structured word-RAM code just like `wram_exec`, and additionally resolves
register reads (`s.regs i`), frames (`∀ i, ... → y.regs i = x.regs i`, `Exec`/`ExecWithin.regs_eq`),
bank views (`Data.extend`/`Data.comap`), `Data.havoc`, memory equalities (`y.mem = x.mem`), and
pointwise memory facts (`x.mem a = v`) from the local context automatically, so callers need not
list `[h0, h1, h2, ...]` by hand. -/
tactic_extension wramExec

@[tactic_alt wramExec]
syntax (name := wramExecStar) "wram_exec" "*" Lean.Parser.Tactic.optConfig
  (Lean.Parser.Tactic.discharger)?
  (" [" (Lean.Parser.Tactic.simpStar <|> Lean.Parser.Tactic.simpErase <|>
    Lean.Parser.Tactic.simpLemma),* "]")? : tactic

/-- `wram_simp *` simplifies reads of registers and memory like `wram_simp`, also resolving local
register facts, frames, `Data.extend`/`Data.comap`/`Data.havoc`, and `s'.mem = s.mem` chains
automatically. -/
tactic_extension wramSimp

@[tactic_alt wramSimp]
syntax (name := wramSimpStar) "wram_simp" "*" (Lean.Parser.Tactic.discharger)?
  (" [" (Lean.Parser.Tactic.simpStar <|> Lean.Parser.Tactic.simpErase <|>
    Lean.Parser.Tactic.simpLemma),* "]")? : tactic

/-- `regs_frame` proves a fact about the registers after a sequence of calls from the frames of the
calls: an equation such as `z.regs a = v`, a conjunction or `Prop`-valued structure of such
equations, such as `Parameters L H z`, or the frame `∀ i, i ≠ r → i ≠ r' → z.regs i = x.regs i` of
the sequence. -/
syntax (name := regsFrame) "regs_frame" : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| wram_exec * $cfg:optConfig $[$d?:discharger]? $[[$args,*]]?) =>
    RegsFrame.elabWramExecStar cfg d? (args.map (·.getElems.map (·.raw)) |>.getD #[])
  | `(tactic| wram_simp * $[$d?:discharger]? $[[$args,*]]?) =>
    RegsFrame.elabWramSimpStar d? (args.map (·.getElems.map (·.raw)) |>.getD #[])
  | `(tactic| regs_frame) => RegsFrame.elabRegsFrame

end Cslib.WordRAM

end
