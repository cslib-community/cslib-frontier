/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Program.WP
public import CslibFrontier.Computability.WordRAM.Structured
public import CslibFrontier.Computability.WordRAM.SymbolicExec.Init
public import CslibFrontier.Computability.WordRAM.SymbolicExec.WP
public import CslibFrontier.Tactic.Fits
public import CslibFrontier.Tactic.WramOmega
public meta import CslibFrontier.Computability.WordRAM.SymbolicExec.Engine

/-!
# Symbolic execution of structured word-RAM code

`Cslib.WordRAM.WP w c x Q` states that the structured program `c` leads from `x` to some data `y`
within some number `T` of instructions such that `Q y T`. `Cslib.WordRAM.WP.Exact` is the same
form of `Cslib.WordRAM.Exec`, for specifications that state the exact instruction count.

The tactic `wram_exec` applies these rules along the syntax of the program, simplifying reads with
`wram_simps` (`Data.reduceRegs`, `Data.reduceMem`, `Data.reduceWriteMem`, `Basis.reduceInterp`).
`wram_simp` simplifies reads in postconditions and `wram_bounded` proves word-sizedness of data
built by writes.

Weakest-precondition rules live in `CslibFrontier.Computability.WordRAM.SymbolicExec.WP` and the
metaprogramming engine lives in `CslibFrontier.Computability.WordRAM.SymbolicExec.Engine` (loaded
via `public meta import` to keep metaprogramming internals out of non-meta kernel interfaces).

## Main definitions

* `Cslib.WordRAM.WP`, `Cslib.WordRAM.WP.Exact`: re-exported weakest-precondition predicates.
* `wram_exec`, `wram_simp`, `wram_bounded`: symbolic execution, read simplification, and
  word-sizedness tactics.
* `Cslib.WordRAM.Data.reduceRegs`, `Cslib.WordRAM.Data.reduceMem`,
  `Cslib.WordRAM.Data.reduceWriteMem`, `Cslib.WordRAM.Basis.reduceInterp`: simplification
  procedures registered in `wram_simps`.
-/

public section

namespace Cslib.WordRAM

namespace Data

open Lean Meta in
/-- `simp` procedure reading a register after `Data.set` and `Data.write`. Register names that
evaluate to literals are compared directly; others by hypotheses `j ≠ i`, `j ∉ Set.range f`,
`Function.Injective f` and instances of `∀ xs, a ≠ b`, or by the discharger on their values. -/
simproc ↓ [wram_simps] reduceRegs (Data.regs _ _) := WP.Exec.reduceRegsStep

open Lean Meta in
/-- `simp` procedure reading memory after `Data.set` and `Data.write`, deciding whether two
addresses are equal with the discharger. -/
simproc [wram_simps] reduceMem (Data.mem _ _) := WP.Exec.reduceMemStep

open Lean Meta in
/-- `simp` procedure rewriting the memory after `Data.write`, when it is not read at an address, to
`Function.update` (`Data.write_mem`), for instance as the argument of a definition. -/
simproc [wram_simps] reduceWriteMem (Data.mem _) := fun e => do
  let_expr Data.mem r d := e | return .continue
  let_expr Data.write _ x a v := d | return .continue
  let proof := mkAppN (mkConst ``Data.write_mem) #[r, x, a, v]
  let some (_, _, rhs) := (← inferType proof).eq? | return .continue
  return .visit { expr := rhs, proof? := proof }

end Data

attribute [wram_simps] Data.set_regs_self Data.set_regs_of_ne Data.set_mem Data.write_regs
  BinOp.eval BinOp.evalExact fits_zero Nat.add_zero Nat.zero_add Nat.add_sub_cancel
  Nat.add_sub_cancel_left Nat.sub_zero Nat.sub_self Nat.lt_irrefl Nat.not_lt_zero Nat.zero_lt_succ
  Nat.add_one_ne_zero not_true_eq_false not_false_eq_true and_self and_true true_and

open Lean Meta in
/-- `simp` procedure evaluating an operation `B.interp w f vals` of a basis given by a definition,
such as `Basis.additive`, when it unfolds to a value `some v` (`WP.alu`). -/
dsimproc ↓ [wram_simps] Basis.reduceInterp (Basis.interp _ _ _ _) := fun e => do
  let_expr Basis.interp _ _ _ _ := e | return .continue
  let e ← whnfD e
  return if e.isAppOfArity ``Option.some 2 then .visit e else .continue

/- The arguments `![i, j]` of a binary operation, for `WP.alu`. -/
attribute [wram_simps] Matrix.cons_val_zero Matrix.cons_val_one

/-- `wram_exec` symbolically executes structured word-RAM code (`Cslib.WordRAM.Code`) on a goal
`∃ y, ExecWithin w c x y T ∧ P y`, `ExecWithin w c x y T`, `Cslib.WordRAM.WP w c x Q`, or their
`Exec` / `WP.Exact` counterparts. Supports `-split`, `(disch := tac)`, and `[h₁, h₂]` hints. -/
syntax (name := wramExec) "wram_exec" Lean.Parser.Tactic.optConfig (Lean.Parser.Tactic.discharger)?
  (" [" (Lean.Parser.Tactic.simpStar <|> Lean.Parser.Tactic.simpErase <|>
    Lean.Parser.Tactic.simpLemma),* "]")? : tactic

/-- `wram_simp [h₁, h₂]` simplifies reads of registers and memory after `Data.set` and
`Data.write` with the simp set of `wram_exec`, typically in the postcondition `wram_exec` leaves.
`wram_simp (disch := tac)` sets the discharger, and `wram_simp at h` works on hypotheses. -/
syntax (name := wramSimp) "wram_simp" (Lean.Parser.Tactic.discharger)?
  (" [" (Lean.Parser.Tactic.simpStar <|> Lean.Parser.Tactic.simpErase <|>
    Lean.Parser.Tactic.simpLemma),* "]")? (Lean.Parser.Tactic.location)? : tactic

/-- `wram_bounded` proves `y.Bounded w` for data `y` built by `Data.set` and `Data.write` from data
`x` with a hypothesis `x.Bounded w`. -/
syntax (name := wramBounded) "wram_bounded" : tactic

open Lean Meta Elab Tactic in
elab_rules : tactic
  | `(tactic| wram_bounded) => liftMetaTactic WP.Exec.boundedGoals
  | `(tactic| wram_simp $[$d?:discharger]? $[[$args,*]]? $[$loc?:location]?) => do
    let args := args.map (·.getElems.map (·.raw)) |>.getD #[]
    let autoWram := wram.exec.autoWramOmega.get (← getOptions)
    WP.Exec.withSimpContext (← liftMacroM <| WP.Exec.dischOf d? autoWram) args
      fun ctx simprocs disch =>
        discard <| simpLocation ctx simprocs disch (expandOptLocation (mkOptionalNode loc?))
  | `(tactic| wram_exec $cfg:optConfig $[$d?:discharger]? $[[$args,*]]?) =>
    WP.Exec.runWramExec cfg d? (args.map (·.getElems.map (·.raw)) |>.getD #[])

end Cslib.WordRAM

end
