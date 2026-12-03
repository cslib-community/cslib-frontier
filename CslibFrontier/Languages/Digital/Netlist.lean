/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Encoding.Check
public import CslibFrontier.Computability.Circuit.Encoding.Evaluation
public import Cslib.Foundations.Data.BitString
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn

/-!
# Synchronous gate-level netlists and their step maps

A synchronous netlist (`Cslib.Digital.Netlist`) has `inputs` input bits, `regs` D flip-flops on
one common clock, and gates `AND`, `OR`, `XOR`, `XNOR` (two operands) and `NOT` (one operand),
the operations of the signature `Cslib.Digital.signature`. Its signals are numbered:

* `0` to `inputs - 1`: the inputs;
* `inputs` to `inputs + regs - 1`: the outputs `Q` of the flip-flops, in order;
* `inputs + regs + j`: the output of gate `j`.

The gates are a list of operations with the numbers of the signals they read, and each
flip-flop's input `D` is a signal number: together they are a circuit code of CSLib's circuit
library (`Cslib.Circuits.Circuit.code`) on the `inputs + regs` signals of the inputs and the
flip-flop outputs, with one output per flip-flop (`Cslib.Digital.Netlist.code`). The netlist is
*well formed* (`Cslib.Digital.Netlist.WellFormed`) when this code is the code of a circuit: every
gate reads only inputs, flip-flop outputs and earlier gates, so the combinational logic has no
loop, and every `D` is an existing signal. The reader of netlist text
(`Cslib.Digital.Text.parse`) sorts the gates and rejects a combinational loop.

**Semantics.** One clock cycle is the step map
`Cslib.Digital.Netlist.step : BitString inputs → BitString regs → BitString regs`: with the
inputs `u` and the state `x`, the gates are evaluated in order by the library's evaluation of
circuit codes (`Cslib.Circuits.evalCode`), and flip-flop `i` takes the value of its `D` signal.
The state after `t` cycles with constant inputs `u` is `(N.step u)^[t] x`. Reading a signal number
that does not exist gives `false`; this never happens in a well-formed netlist, whose step map is
the evaluation of its circuit (`Cslib.Digital.Netlist.step_eq_eval`).

## Main definitions

* `Cslib.Digital.Op`, `Cslib.Digital.signature`, `Cslib.Digital.interpretation`: the gates.
* `Cslib.Digital.Netlist`, `Cslib.Digital.Netlist.WellFormed`, `Cslib.Digital.Netlist.circuit`.
* `Cslib.Digital.Netlist.signals`, `Cslib.Digital.Netlist.step`: the semantics.

## Main results

* `Cslib.Digital.Netlist.step_eq_eval`: the step map of a well-formed netlist is the evaluation of
  its circuit, on the inputs followed by the state.
-/

@[expose] public section

namespace Cslib.Digital

open Cslib.Circuits

/-- The gates of a netlist. -/
inductive Op where
  /-- `Y = !A`. -/
  | not
  /-- `Y = A && B`. -/
  | and
  /-- `Y = A || B`. -/
  | or
  /-- `Y = A ⊕ B`. -/
  | xor
  /-- `Y = !(A ⊕ B)`. -/
  | xnor
  deriving DecidableEq, Repr

/-- The gate signature: `NOT` is unary, the others binary. -/
abbrev signature : Signature where
  Op := Op
  Arity
    | .not => 1
    | .and | .or | .xor | .xnor => 2

/-- The Boolean meaning of the gates. -/
def interpretation : Interpretation signature Bool
  | .not, y => !y 0
  | .and, y => y 0 && y 1
  | .or, y => y 0 || y 1
  | .xor, y => y 0 ^^ y 1
  | .xnor, y => !(y 0 ^^ y 1)

/-- A synchronous gate-level netlist: `inputs` inputs, one D flip-flop per entry of `next` (the
signal number of its input `D`), and the gates, each an operation with the numbers of the signals
it reads, with signals numbered as in the module documentation. -/
structure Netlist where
  /-- The number of inputs. -/
  inputs : ℕ
  /-- The signal number of the input `D` of each flip-flop. -/
  next : List ℕ
  /-- The gates, with the numbers of the signals they read. -/
  gates : List (Op × List ℕ)
  deriving DecidableEq, Repr

namespace Netlist

variable (N : Netlist)

/-- The number of flip-flops. -/
abbrev regs : ℕ := N.next.length

/-- The number of signals: inputs, flip-flop outputs and gate outputs. -/
def signalCount : ℕ := N.inputs + N.regs + N.gates.length

/-- The combinational logic as a circuit code on the `inputs + regs` signals of the inputs and the
flip-flop outputs: the gates, and the inputs `D` of the flip-flops as outputs. -/
def code : List (signature.Op × List ℕ) × List ℕ := (N.gates, N.next)

/-- **Well-formedness**: every gate has as many operands as its arity and reads only signals
numbered below its own (the gates are in topological order, so there is no combinational loop),
and every flip-flop input is an existing signal. -/
def WellFormed : Bool :=
  codeCheck signature (N.inputs + N.regs) N.gates && N.next.all (· < N.signalCount)

/-- A netlist is well formed exactly when its code is the code of a circuit. -/
theorem wellFormed_iff : N.WellFormed = true ↔
    (Circuit.ofCode (N.inputs + N.regs) N.regs N.code : Option (Circuit signature _ _)).isSome := by
  rw [Circuit.isSome_ofCode_iff, WellFormed, Bool.and_eq_true, codeCheck_eq_true_iff,
    List.all_eq_true]
  simp [code, signalCount, Nat.add_assoc]

/-- The circuit of a well-formed netlist: its combinational logic, from the inputs and the state
to the next state. -/
def circuit (h : N.WellFormed = true) : Circuit signature (N.inputs + N.regs) N.regs :=
  (Circuit.ofCode _ _ N.code).get ((N.wellFormed_iff).1 h)

/-- The values of all signals in one clock cycle, from the inputs `u` and the state `x`. -/
def signals (u : BitString N.inputs) (x : BitString N.regs) : List Bool :=
  evalCode interpretation false (List.ofFn u ++ List.ofFn x) N.gates

/-- **The step map**: the state after one clock cycle, from the inputs `u` and the state `x`.
Flip-flop `i` takes the value of its input `D`. -/
def step (u : BitString N.inputs) (x : BitString N.regs) : BitString N.regs :=
  fun i => (N.signals u x).getD (N.next.getD i 0) false

/-- **The step map is the evaluation of the netlist's circuit** on the inputs followed by the
state. -/
theorem step_eq_eval (h : N.WellFormed = true) (u : BitString N.inputs) (x : BitString N.regs) :
    N.step u x = (N.circuit h).eval interpretation (Fin.append u x) := by
  have hc : (N.circuit h).code = N.code :=
    Circuit.code_of_ofCode_eq_some (Option.some_get _).symm
  funext i
  rw [Circuit.eval_eq_getD _ _ false, List.ofFn_fin_append]
  have h1 : (N.circuit h).code.1 = N.gates := by rw [hc]; rfl
  have h2 : ((N.circuit h).outputs i).toNat = N.next.getD i 0 := by
    have := congrArg (fun l => l.getD i 0) (congrArg Prod.snd hc)
    simpa [Circuit.code, code, List.getD_eq_getElem?_getD] using this
  rw [h1, h2]
  rfl

end Netlist

/-- The entry `j` of a list with one more entry `a` at its end. -/
theorem getD_append_singleton {α : Type} (l : List α) (a d : α) (j : ℕ) :
    (l ++ [a]).getD j d = if j < l.length then l.getD j d else if j = l.length then a else d := by
  split_ifs with h1 h2
  · exact List.getD_append _ _ _ _ h1
  · subst h2
    rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
    rfl
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_eq_default _ _ (by simp; omega)]

/-- The value of signal `j` before the gates: input `j`, or the state of flip-flop `j - k`. -/
theorem getD_ofFn_append {k n : ℕ} (u : BitString k) (x : BitString n) (j : ℕ) :
    (List.ofFn u ++ List.ofFn x).getD j false =
      if h : j < k then u ⟨j, h⟩ else if h' : j - k < n then x ⟨j - k, h'⟩ else false := by
  split_ifs with h1 h2
  · rw [List.getD_append _ _ _ _ (by simpa using h1), List.getD_eq_getElem _ _ (by simpa using h1),
      List.getElem_ofFn]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_ofFn,
      List.getD_eq_getElem _ _ (by simpa using h2), List.getElem_ofFn]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_ofFn,
      List.getD_eq_default _ _ (by simp; omega)]

end Cslib.Digital
