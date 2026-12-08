/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Modular.Subtract
public import CslibFrontier.Computability.Circuit.Boolean.CarryLookahead.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Native modular subtraction generation

Certifies polynomial-time generation of `(subtract w).code` directly from its typed
complement-plus-carry definition via typed `@[fun_prop]` `(·.code)` rules. All circuit gates, wire
references, and output selectors are charged from unary width.

## Main results

* `Cslib.Circuits.Boolean.Modular.computableInPolyTime_subtractInputs`,
  `Cslib.Circuits.Boolean.Modular.computableCircuitCode_subtractInputs`: typed `@[fun_prop]`
  generation of `(subtractInputs w).code`.
* `Cslib.Circuits.Boolean.Modular.computableInPolyTime_subtract`,
  `Cslib.Circuits.Boolean.Modular.computableCircuitCode_subtract`: typed `@[fun_prop]` generation of
  `(subtract w).code`.
-/

public section

namespace Cslib.Circuits.Boolean.Modular

open Turing.MultiTapeTM ComputableInPolyTime

/-- Emit the code of the complemented-input and incoming-carry stage `subtractInputs w` from unary
width. -/
theorem computableInPolyTime_subtractInputs :
    ComputableInPolyTime (fun w => (subtractInputs w).code) encUnary encCode := by
  unfold subtractInputs
  have hnot : Circuit.ComputableCircuitCode
      (fun w => Circuit.pi fun i : Fin w => (Formula.input (Fin.natAdd w i)).not.toCircuit)
      encUnary encOp := by
    refine Circuit.computableCircuitCode_pi (by polytime) id'
      (Circuit.computableCircuitCode_of_computableInPolyTime ?_)
    apply computableInPolyTime_code_not_toCircuit (by polytime)
    apply computableInPolyTime_code_input_toCircuit
    simp only [Fin.val_natAdd]
    polytime
  have htrue : Circuit.ComputableCircuitCode
      (fun w => Circuit.oneGate (σ := signature) (n := w + w) (.const true) Fin.elim0)
      encUnary encOp :=
    Circuit.computableCircuitCode_of_computableInPolyTime
      (Circuit.computableInPolyTime_code_oneGate (σ := signature) (encOp := encOp)
        (.const true) (by polytime) fun j => Fin.elim0 j)
  polytime

/-- `@[fun_prop]` rule for `subtractInputs` in typed circuit compositions. -/
@[fun_prop] theorem computableCircuitCode_subtractInputs {α : Type} {enc : α ↪ List Bool}
    {w : α → ℕ} (hw : ComputableInPolyTime w enc encUnary) :
    Circuit.ComputableCircuitCode (fun a => subtractInputs (w a)) enc encOp :=
  Circuit.computableCircuitCode_of_computableInPolyTime
    (computableInPolyTime_subtractInputs.comp hw)

/-- Full generation is polynomial-time in unary width, including binary gate and output indices. -/
theorem computableInPolyTime_subtract :
    ComputableInPolyTime (fun w => (subtract w).code) encUnary encCode := by
  polytime [subtract]

/-- `@[fun_prop]` rule for `subtract` in typed circuit compositions. -/
@[fun_prop] theorem computableCircuitCode_subtract {α : Type} {enc : α ↪ List Bool}
    {w : α → ℕ} (hw : ComputableInPolyTime w enc encUnary) :
    Circuit.ComputableCircuitCode (fun a => subtract (w a)) enc encOp :=
  Circuit.computableCircuitCode_of_computableInPolyTime
    (computableInPolyTime_subtract.comp hw)

end Cslib.Circuits.Boolean.Modular
