/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Monotone.Basic
public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Complexity
public import Cslib.Computability.Circuit.Program
public import Mathlib.Logic.Equiv.Fin.Basic
import CslibFrontier.Computability.Circuit.CastLE
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Computability.Circuit.Simulation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

/-!
# Monotone Boolean matrix multiplication and gate-bypassing surgery

This module sets up `m × p × q` Boolean matrix multiplication over the canonical monotone Boolean
circuit basis `Cslib.Circuits.Monotone` (`const false`, `const true`, binary `∧`, binary `∨`),
together with exact schoolbook upper bounds and gate-bypassing / input-fixing circuit surgery used
in `CslibFrontier.Computability.Circuit.Monotone.MatrixMult.LowerBound` to prove the exact
Paterson (1975) and Mehlhorn–Galil (1976) lower bounds [Paterson1975], [MehlhornGalil1976].

1. **OR-gate cost and monotonicity (`Cslib.Circuits.Monotone`):**
   * `orCost`: counts `.or` gates (`1` for `.or`, `0` otherwise), complementing `andCost` and
     `binaryCost` (`andCost_add_orCost`, `Program.cost_andCost_add_cost_orCost`,
     `Program.cost_binaryCost_le`).
   * `Program.trace_mono`, `Circuit.eval_mono`: pointwise monotonicity of monotone circuit
     evaluation.
2. **Circuit surgery (`bypassProgram`, `bypassCircuit`, `fixInputCircuit`):**
   * `bypassProgram` replaces any subset of gates by strictly earlier wires (turning bypassed
     gates into `.const false` of `0` binary cost) without reindexing `Fin g`, yielding exact
     weighted cost accounting (`cost_bypassProgram_add`), fixed-input preservation
     (`trace_bypassProgram_eq_of_eq`), and pointwise monotone bounds (`trace_bypassProgram_le`,
     `le_trace_bypassProgram`).
   * `fixInputCircuit` fixes a single input coordinate to a Boolean constant via `Circuit.comp`
     with a single `.const` gate, preserving `andCost`, `orCost`, and `binaryCost`.
3. **Boolean matrix multiplication and schoolbook upper bound
   (`Cslib.Circuits.Monotone.MatrixMult`):**
   * `idxA`, `idxB`, `outIdx`, `mkBoolMatMulInput`, `boolMatMulFn`: `m × p × q` Boolean matrix
     multiplication `(A ⊗ B)_{i, j} = ⋁_k (A_{i, k} ∧ B_{k, j})`.
   * `boolMatMulCircuit`: explicit schoolbook circuit built via `Circuit.pi` with exactly
     `m * p * q` AND gates, `m * q * (p - 1)` OR gates, `0` constant gates, and total size
     `m * q * (2 * p - 1)` (`ecomplexity_boolMatMulFn_le`).

## Main definitions

* `Cslib.Circuits.Monotone.orCost`
* `Cslib.Circuits.Monotone.wireRank`, `Cslib.Circuits.Monotone.resolveWire`,
  `Cslib.Circuits.Monotone.bypassProgram`, `Cslib.Circuits.Monotone.bypassCircuit`,
  `Cslib.Circuits.Monotone.fixInputCircuit`
* `Cslib.Circuits.Monotone.MatrixMult.idxA`, `Cslib.Circuits.Monotone.MatrixMult.idxB`,
  `Cslib.Circuits.Monotone.MatrixMult.outIdx`,
  `Cslib.Circuits.Monotone.MatrixMult.mkBoolMatMulInput`,
  `Cslib.Circuits.Monotone.MatrixMult.boolMatMulFn`,
  `Cslib.Circuits.Monotone.MatrixMult.boolMatMulCircuit`

## Main results

* `Cslib.Circuits.Monotone.Program.cost_andCost_add_cost_orCost`,
  `Cslib.Circuits.Monotone.Circuit.cost_binaryCost_le_size`,
  `Cslib.Circuits.Monotone.Program.trace_mono`, `Cslib.Circuits.Monotone.Circuit.eval_mono`
* `Cslib.Circuits.Monotone.cost_bypassProgram_add`,
  `Cslib.Circuits.Monotone.eval_bypassCircuit_eq_of_eq`,
  `Cslib.Circuits.Monotone.eval_bypassCircuit_le`,
  `Cslib.Circuits.Monotone.le_eval_bypassCircuit`,
  `Cslib.Circuits.Monotone.eval_fixInputCircuit`,
  `Cslib.Circuits.Monotone.cost_fixInputCircuit`
* `Cslib.Circuits.Monotone.MatrixMult.boolMatMulCircuit_computes`,
  `Cslib.Circuits.Monotone.MatrixMult.boolMatMulCircuit_size`,
  `Cslib.Circuits.Monotone.MatrixMult.boolMatMulCircuit_andCost`,
  `Cslib.Circuits.Monotone.MatrixMult.boolMatMulCircuit_orCost`,
  `Cslib.Circuits.Monotone.MatrixMult.boolMatMulCircuit_binaryCost`,
  `Cslib.Circuits.Monotone.MatrixMult.ecomplexity_boolMatMulFn_le`

## References

* [M. S. Paterson, *Complexity of monotone networks for Boolean matrix product*][Paterson1975]
* [K. Mehlhorn and Z. Galil, *Monotone switching circuits and Boolean matrix
  product*][MehlhornGalil1976]
-/

public section

namespace Cslib.Circuits.Monotone

/-! ### OR-gate cost and monotonicity -/

/-- Count OR gates, with constants and AND gates free. -/
@[expose] def orCost : Op → ℕ
  | .or => 1
  | _ => 0

/-- An OR gate has `orCost` equal to `1`. -/
@[simp] theorem orCost_or : orCost .or = 1 := rfl

/-- An AND gate has `orCost` equal to `0`. -/
@[simp] theorem orCost_and : orCost .and = 0 := rfl

/-- A constant gate has `orCost` equal to `0`. -/
@[simp] theorem orCost_const (b : Bool) : orCost (.const b) = 0 := rfl

/-- `andCost` and `orCost` partition `binaryCost`. -/
theorem andCost_add_orCost (op : Op) : andCost op + orCost op = binaryCost op := by
  cases op <;> rfl

/-- Every operation in the monotone basis has `binaryCost` at most `1`. -/
theorem binaryCost_le_one (op : Op) : binaryCost op ≤ 1 := by
  cases op <;> simp [binaryCost]

/-- For any monotone program, `andCost` plus `orCost` equals `binaryCost`. -/
theorem Program.cost_andCost_add_cost_orCost {n g : ℕ} (P : Program signature n g) :
    P.cost andCost + P.cost orCost = P.cost binaryCost := by
  rw [Program.cost_eq_sum, Program.cost_eq_sum, Program.cost_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => andCost_add_orCost (P.lines k).op

/-- Every monotone program has `binaryCost` at most its gate count. -/
theorem Program.cost_binaryCost_le {n g : ℕ} (P : Program signature n g) :
    P.cost binaryCost ≤ g := by
  simpa using P.cost_le_mul binaryCost_le_one

/-- For any monotone circuit, `andCost` plus `orCost` equals `binaryCost`. -/
theorem Circuit.cost_andCost_add_cost_orCost {n o : ℕ} (C : Circuit signature n o) :
    C.program.cost andCost + C.program.cost orCost = C.program.cost binaryCost :=
  Program.cost_andCost_add_cost_orCost C.program

/-- Every monotone circuit has `binaryCost` at most its size. -/
theorem Circuit.cost_binaryCost_le_size {n o : ℕ} (C : Circuit signature n o) :
    C.program.cost binaryCost ≤ C.size :=
  Program.cost_binaryCost_le C.program

/-- Every wire trace of a monotone program is monotone in the Boolean input vector. -/
theorem Program.trace_mono {n g : ℕ} (P : Program signature n g) {x y : Fin n → Bool}
    (h : ∀ v, x v ≤ y v) (w : Wire n g) :
    P.trace interpretation x w ≤ P.trace interpretation y w :=
  P.trace_rel (fun a b => a ≤ b) h (fun k _ _ hab => interpretation_mono (P.lines k).op hab) w

/-- Every output of a monotone circuit is monotone in the Boolean input vector. -/
theorem Circuit.eval_mono {n o : ℕ} (C : Circuit signature n o) {x y : Fin n → Bool}
    (h : ∀ v, x v ≤ y v) (out : Fin o) :
    C.eval interpretation x out ≤ C.eval interpretation y out :=
  Program.trace_mono C.program h (C.outputs out)

/-! ### Wire ranking, program construction from lines, and gate bypassing -/

/-- Topological rank of a wire: inputs have rank `0` and gate `k` has rank `k.val + 1`. -/
@[expose] def wireRank {n g : ℕ} : Wire n g → ℕ
  | .input _ => 0
  | .gate k => k.val + 1

@[simp] theorem wireRank_input {n g : ℕ} (i : Fin n) :
    wireRank (Wire.input (gateCount := g) i) = 0 := rfl

@[simp] theorem wireRank_gate {n g : ℕ} (k : Fin g) :
    wireRank (Wire.gate (inputCount := n) k) = k.val + 1 := rfl

/-- Every wire read by line `k` has strictly smaller `wireRank` than `.gate k`. -/
theorem wireRank_child_lt {n g : ℕ} (P : Program signature n g) (k : Fin g)
    (a : Fin (signature.Arity (P.lines k).op)) :
    wireRank ((P.lines k).wires a) < wireRank (Wire.gate (inputCount := n) k) := by
  cases hw : (P.lines k).wires a with
  | input i => simp
  | gate j =>
    have hlt := P.lt_of_lines_wires_eq_gate k a j hw
    simp only [wireRank_gate]
    omega

/-- Follow a chain of strictly-earlier wire replacements to its unreplaced target wire. -/
@[expose] def resolveWire {n g : ℕ} (repl : Fin g → Option (Wire n g))
    (hrepl : ∀ k w, repl k = some w → wireRank w < wireRank (Wire.gate (inputCount := n) k)) :
    Wire n g → Wire n g
  | .input i => .input i
  | .gate k =>
    match _ : repl k with
    | none => .gate k
    | some w => resolveWire repl hrepl w
termination_by w => wireRank w
decreasing_by exact hrepl k w ‹_›

@[simp] theorem resolveWire_input {n g : ℕ} (repl : Fin g → Option (Wire n g))
    (hrepl : ∀ k w, repl k = some w → wireRank w < wireRank (Wire.gate (inputCount := n) k))
    (i : Fin n) :
    resolveWire repl hrepl (.input i) = .input i := by
  rw [resolveWire]

theorem resolveWire_gate_none {n g : ℕ} (repl : Fin g → Option (Wire n g))
    (hrepl : ∀ k w, repl k = some w → wireRank w < wireRank (Wire.gate (inputCount := n) k))
    {k : Fin g} (hk : repl k = none) :
    resolveWire repl hrepl (.gate k) = .gate k := by
  rw [resolveWire]
  split
  · rfl
  · rename_i w hw
    exact absurd (hk.symm.trans hw) (by simp)

theorem resolveWire_gate_some {n g : ℕ} (repl : Fin g → Option (Wire n g))
    (hrepl : ∀ k w, repl k = some w → wireRank w < wireRank (Wire.gate (inputCount := n) k))
    {k : Fin g} {w : Wire n g} (hk : repl k = some w) :
    resolveWire repl hrepl (.gate k) = resolveWire repl hrepl w := by
  conv_lhs => rw [resolveWire]
  split
  · rename_i hnone
    exact absurd (hk.symm.trans hnone) (by simp)
  · rename_i w' hw'
    cases Option.some.inj (hk.symm.trans hw')
    rfl

/-- Resolving a wire never increases its `wireRank`. -/
theorem wireRank_resolveWire_le {n g : ℕ} (repl : Fin g → Option (Wire n g))
    (hrepl : ∀ k w, repl k = some w → wireRank w < wireRank (Wire.gate (inputCount := n) k))
    (w : Wire n g) :
    wireRank (resolveWire repl hrepl w) ≤ wireRank w := by
  induction hr : wireRank w using Nat.strong_induction_on generalizing w with
  | _ r ih =>
    cases w with
    | input i => simp [← hr]
    | gate k =>
      cases hk : repl k with
      | none =>
        rw [resolveWire_gate_none repl hrepl hk, hr]
      | some w' =>
        rw [resolveWire_gate_some repl hrepl hk]
        have hlt : wireRank w' < r := hr ▸ hrepl k w' hk
        exact (ih (wireRank w') hlt w' rfl).trans (Nat.le_of_lt hlt)

/-- Narrow a wire whose `wireRank` is at most `m` into `Wire n m`. -/
private def shrinkWire {n g m : ℕ} : (w : Wire n g) → wireRank w ≤ m → Wire n m
  | .input i, _ => .input i
  | .gate j, hw => .gate ⟨j.val, by simp only [wireRank_gate] at hw; omega⟩

private theorem castLE_shrinkWire {n g m : ℕ} (hm : m ≤ g) (w : Wire n g)
    (hw : wireRank w ≤ m) :
    Wire.castLE hm (shrinkWire w hw) = w := by
  cases w <;> rfl

/-- Bypass every gate `k` with `repl k = some w` by turning line `k` into `.const false` and
rewiring all remaining gates through `resolveWire repl hrepl`. -/
def bypassProgram {n g : ℕ} (P : Program signature n g) (repl : Fin g → Option (Wire n g))
    (hrepl : ∀ k w, repl k = some w → wireRank w < wireRank (Wire.gate (inputCount := n) k)) :
    Program signature n g :=
  Program.ofLines fun k =>
    match repl k with
    | some _ => ⟨.const false, Fin.elim0⟩
    | none =>
      ⟨(P.lines k).op, fun a =>
        shrinkWire (resolveWire repl hrepl ((P.lines k).wires a))
          (Nat.le_of_lt_succ ((wireRank_resolveWire_le repl hrepl _).trans_lt
            (wireRank_child_lt P k a)))⟩

theorem lines_bypassProgram_some {n g : ℕ} (P : Program signature n g)
    (repl : Fin g → Option (Wire n g))
    (hrepl : ∀ k w, repl k = some w → wireRank w < wireRank (Wire.gate (inputCount := n) k))
    {k : Fin g} {w : Wire n g} (hk : repl k = some w) :
    (bypassProgram P repl hrepl).lines k = ⟨.const false, Fin.elim0⟩ := by
  rw [bypassProgram, Program.lines_ofLines]
  simp only [hk]
  exact Line.ext rfl (funext fun a => a.elim0)

theorem lines_bypassProgram_none {n g : ℕ} (P : Program signature n g)
    (repl : Fin g → Option (Wire n g))
    (hrepl : ∀ k w, repl k = some w → wireRank w < wireRank (Wire.gate (inputCount := n) k))
    {k : Fin g} (hk : repl k = none) :
    (bypassProgram P repl hrepl).lines k =
      (P.lines k).mapWires (resolveWire repl hrepl) := by
  rw [bypassProgram, Program.lines_ofLines]
  simp only [hk]
  exact Line.ext rfl (funext fun _ => castLE_shrinkWire k.isLt.le _ _)

/-- Bypassing gates drops their weighted cost whenever `.const false` costs `0`. -/
theorem cost_bypassProgram_add {n g : ℕ} (P : Program signature n g)
    (repl : Fin g → Option (Wire n g))
    (hrepl : ∀ k w, repl k = some w → wireRank w < wireRank (Wire.gate (inputCount := n) k))
    (cost : Op → ℕ) (hfalse : cost (.const false) = 0) :
    (bypassProgram P repl hrepl).cost cost +
        ∑ k ∈ Finset.univ.filter (fun k : Fin g => (repl k).isSome), cost (P.lines k).op =
      P.cost cost := by
  rw [Program.cost_eq_sum, Program.cost_eq_sum]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin g => (repl k).isSome)
    (fun k => cost (P.lines k).op)]
  rw [add_comm]
  congr 1
  have hzero : ∀ k : Fin g, (repl k).isSome = true →
      cost ((bypassProgram P repl hrepl).lines k).op = 0 := by
    intro k hk
    cases h : repl k with
    | none => simp [h] at hk
    | some w => rw [lines_bypassProgram_some P repl hrepl h]; exact hfalse
  calc ∑ k : Fin g, cost ((bypassProgram P repl hrepl).lines k).op
      = ∑ k ∈ Finset.univ.filter (fun k : Fin g => ¬(repl k).isSome = true),
          cost ((bypassProgram P repl hrepl).lines k).op := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
        exact hzero k hk
    _ = ∑ k ∈ Finset.univ.filter (fun k : Fin g => ¬(repl k).isSome = true),
          cost (P.lines k).op := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        cases h : repl k with
        | none =>
          rw [lines_bypassProgram_none P repl hrepl h, Line.mapWires_op]
        | some w => simp [h] at hk

/-- Parametric relational preservation under `bypassProgram` for any reflexive, transitive relation
preserved by every operation of `Monotone.interpretation`. -/
private theorem trace_bypassProgram_rel {n g : ℕ} (P : Program signature n g)
    (repl : Fin g → Option (Wire n g))
    (hrepl : ∀ k w, repl k = some w → wireRank w < wireRank (Wire.gate (inputCount := n) k))
    (x : Fin n → Bool) (R : Bool → Bool → Prop)
    (hrefl : ∀ b, R b b) (htrans : ∀ a b c, R a b → R b c → R a c)
    (hmono : ∀ (op : Op) (u v : Fin (signature.Arity op) → Bool),
      (∀ a, R (u a) (v a)) → R (interpretation op u) (interpretation op v))
    (hstep : ∀ k w, repl k = some w →
      R (P.trace interpretation x w) (P.trace interpretation x (.gate k)))
    (w : Wire n g) :
    R ((bypassProgram P repl hrepl).trace interpretation x (resolveWire repl hrepl w))
      (P.trace interpretation x w) := by
  induction hr : wireRank w using Nat.strong_induction_on generalizing w with
  | _ r ih =>
    cases w with
    | input i =>
      rw [resolveWire_input, Program.trace_input, Program.trace_input]
      exact hrefl (x i)
    | gate k =>
      cases hk : repl k with
      | some w' =>
        rw [resolveWire_gate_some repl hrepl hk]
        exact htrans _ _ _ (ih (wireRank w') (hr ▸ hrepl k w' hk) w' rfl) (hstep k w' hk)
      | none =>
        rw [resolveWire_gate_none repl hrepl hk, Program.trace_gate, Program.trace_gate,
          lines_bypassProgram_none P repl hrepl hk]
        simp only [Line.mapWires_op, Line.mapWires_wires]
        exact hmono (P.lines k).op _ _ fun a =>
          ih (wireRank ((P.lines k).wires a)) (hr ▸ wireRank_child_lt P k a) _ rfl

/-- On an input where every bypassed gate agrees with its replacement wire, bypassing preserves all
resolved wire values. -/
theorem trace_bypassProgram_eq_of_eq {n g : ℕ} (P : Program signature n g)
    (repl : Fin g → Option (Wire n g))
    (hrepl : ∀ k w, repl k = some w → wireRank w < wireRank (Wire.gate (inputCount := n) k))
    (x : Fin n → Bool)
    (heq : ∀ k w, repl k = some w → P.trace interpretation x (.gate k) = P.trace interpretation x w)
    (w : Wire n g) :
    (bypassProgram P repl hrepl).trace interpretation x (resolveWire repl hrepl w) =
      P.trace interpretation x w :=
  trace_bypassProgram_rel P repl hrepl x (· = ·) (fun _ => rfl) (fun _ _ _ h1 h2 => h1.trans h2)
    (fun _ _ _ h => congrArg _ (funext h)) (fun k w hk => (heq k w hk).symm) w

/-- If every bypassed gate's replacement wire is `≤` the gate at input `x`, then every resolved wire
in `bypassProgram P` is `≤` the original wire at `x`. -/
theorem trace_bypassProgram_le {n g : ℕ} (P : Program signature n g)
    (repl : Fin g → Option (Wire n g))
    (hrepl : ∀ k w, repl k = some w → wireRank w < wireRank (Wire.gate (inputCount := n) k))
    (x : Fin n → Bool)
    (hle : ∀ k w, repl k = some w → P.trace interpretation x w ≤ P.trace interpretation x (.gate k))
    (w : Wire n g) :
    (bypassProgram P repl hrepl).trace interpretation x (resolveWire repl hrepl w) ≤
      P.trace interpretation x w :=
  trace_bypassProgram_rel P repl hrepl x (· ≤ ·) Bool.le_refl (fun _ _ _ h1 h2 => h1.trans h2)
    (fun op _ _ h => interpretation_mono op h) hle w

/-- If every bypassed gate is `≤` its replacement wire at input `x`, then every original wire is `≤`
its resolved wire in `bypassProgram P` at `x`. -/
theorem le_trace_bypassProgram {n g : ℕ} (P : Program signature n g)
    (repl : Fin g → Option (Wire n g))
    (hrepl : ∀ k w, repl k = some w → wireRank w < wireRank (Wire.gate (inputCount := n) k))
    (x : Fin n → Bool)
    (hle : ∀ k w, repl k = some w → P.trace interpretation x (.gate k) ≤ P.trace interpretation x w)
    (w : Wire n g) :
    P.trace interpretation x w ≤
      (bypassProgram P repl hrepl).trace interpretation x (resolveWire repl hrepl w) :=
  trace_bypassProgram_rel P repl hrepl x (fun a b => b ≤ a) Bool.le_refl
    (fun _ _ _ h1 h2 => h2.trans h1) (fun op _ _ h => interpretation_mono op h) hle w

/-- Bypass gates in a monotone circuit, resolving the output wires accordingly. -/
@[expose] def bypassCircuit {n o : ℕ} (C : Circuit signature n o)
    (repl : Fin C.size → Option (Wire n C.size))
    (hrepl : ∀ k w, repl k = some w → wireRank w < wireRank (Wire.gate (inputCount := n) k)) :
    Circuit signature n o where
  size := C.size
  program := bypassProgram C.program repl hrepl
  outputs out := resolveWire repl hrepl (C.outputs out)

theorem eval_bypassCircuit_eq_of_eq {n o : ℕ} (C : Circuit signature n o)
    (repl : Fin C.size → Option (Wire n C.size))
    (hrepl : ∀ k w, repl k = some w → wireRank w < wireRank (Wire.gate (inputCount := n) k))
    (x : Fin n → Bool)
    (heq : ∀ k w, repl k = some w →
      C.program.trace interpretation x (.gate k) = C.program.trace interpretation x w) :
    (bypassCircuit C repl hrepl).eval interpretation x = C.eval interpretation x :=
  funext fun out => trace_bypassProgram_eq_of_eq C.program repl hrepl x heq (C.outputs out)

theorem eval_bypassCircuit_le {n o : ℕ} (C : Circuit signature n o)
    (repl : Fin C.size → Option (Wire n C.size))
    (hrepl : ∀ k w, repl k = some w → wireRank w < wireRank (Wire.gate (inputCount := n) k))
    (x : Fin n → Bool)
    (hle : ∀ k w, repl k = some w →
      C.program.trace interpretation x w ≤ C.program.trace interpretation x (.gate k))
    (out : Fin o) :
    (bypassCircuit C repl hrepl).eval interpretation x out ≤ C.eval interpretation x out :=
  trace_bypassProgram_le C.program repl hrepl x hle (C.outputs out)

theorem le_eval_bypassCircuit {n o : ℕ} (C : Circuit signature n o)
    (repl : Fin C.size → Option (Wire n C.size))
    (hrepl : ∀ k w, repl k = some w → wireRank w < wireRank (Wire.gate (inputCount := n) k))
    (x : Fin n → Bool)
    (hle : ∀ k w, repl k = some w →
      C.program.trace interpretation x (.gate k) ≤ C.program.trace interpretation x w)
    (out : Fin o) :
    C.eval interpretation x out ≤ (bypassCircuit C repl hrepl).eval interpretation x out :=
  le_trace_bypassProgram C.program repl hrepl x hle (C.outputs out)

/-- A 1-constant-gate monotone circuit mapping `x` to `Function.update x v₀ b`. -/
private def fixInputGadget (n : ℕ) (v₀ : Fin n) (b : Bool) : Circuit signature n n where
  size := 1
  program := Program.empty.gate ⟨Op.const b, Fin.elim0⟩
  outputs v := if v = v₀ then .gate 0 else .input v

private theorem eval_fixInputGadget (n : ℕ) (v₀ : Fin n) (b : Bool) (x : Fin n → Bool) :
    (fixInputGadget n v₀ b).eval interpretation x = Function.update x v₀ b := by
  funext v
  by_cases hv : v = v₀
  · subst hv
    simp only [fixInputGadget, Circuit.eval, Function.comp_apply, ↓reduceIte, Function.update_self]
    change (Program.empty.gate (⟨Op.const b, Fin.elim0⟩ : Line signature n 0)).eval
      interpretation x (Fin.last 0) = b
    rw [Program.eval_gate_last]
    rfl
  · simp [fixInputGadget, Circuit.eval, hv]

private theorem cost_fixInputGadget (n : ℕ) (v₀ : Fin n) (b : Bool) (cost : Op → ℕ)
    (hconst : cost (.const b) = 0) :
    (fixInputGadget n v₀ b).program.cost cost = 0 := by
  change (Program.empty.gate (⟨Op.const b, Fin.elim0⟩ : Line signature n 0)).cost cost = 0
  rw [Program.cost_gate, Program.cost_empty, zero_add]
  exact hconst

/-- Fix input coordinate `v₀` of a monotone circuit `C` to constant `b : Bool` without adding any
AND or OR gates. -/
def fixInputCircuit {n o : ℕ} (C : Circuit signature n o) (v₀ : Fin n) (b : Bool) :
    Circuit signature n o :=
  C.comp (fixInputGadget n v₀ b)

theorem eval_fixInputCircuit {n o : ℕ} (C : Circuit signature n o) (v₀ : Fin n) (b : Bool)
    (x : Fin n → Bool) :
    (fixInputCircuit C v₀ b).eval interpretation x =
      C.eval interpretation (Function.update x v₀ b) := by
  rw [fixInputCircuit, Circuit.eval_comp, eval_fixInputGadget]

theorem cost_fixInputCircuit {n o : ℕ} (C : Circuit signature n o) (v₀ : Fin n) (b : Bool)
    (cost : Op → ℕ) (hconst : cost (.const b) = 0) :
    (fixInputCircuit C v₀ b).program.cost cost = C.program.cost cost := by
  rw [fixInputCircuit, Circuit.cost_program_comp, cost_fixInputGadget n v₀ b cost hconst,
    zero_add]

/-! ### Boolean matrix multiplication and exact schoolbook upper bound -/

namespace MatrixMult

/-- Input wire index of Boolean matrix entry `A_{i, k}` in an `m × p × q` product. -/
@[expose] def idxA (m p q : ℕ) (i : Fin m) (k : Fin p) : Fin (m * p + p * q) :=
  Fin.castAdd (p * q) (finProdFinEquiv (i, k))

/-- Input wire index of Boolean matrix entry `B_{k, j}` in an `m × p × q` product. -/
@[expose] def idxB (m p q : ℕ) (k : Fin p) (j : Fin q) : Fin (m * p + p * q) :=
  Fin.natAdd (m * p) (finProdFinEquiv (k, j))

/-- Output wire index of Boolean matrix entry `C_{i, j}` in an `m × q` product. -/
@[expose] def outIdx (m q : ℕ) (i : Fin m) (j : Fin q) : Fin (m * q) :=
  finProdFinEquiv (i, j)

theorem idxA_injective {m p q : ℕ} {i₁ i₂ : Fin m} {k₁ k₂ : Fin p}
    (h : idxA m p q i₁ k₁ = idxA m p q i₂ k₂) : i₁ = i₂ ∧ k₁ = k₂ :=
  Prod.mk.inj (finProdFinEquiv.injective (Fin.castAdd_injective (m * p) (p * q) h))

theorem idxB_injective {m p q : ℕ} {k₁ k₂ : Fin p} {j₁ j₂ : Fin q}
    (h : idxB m p q k₁ j₁ = idxB m p q k₂ j₂) : k₁ = k₂ ∧ j₁ = j₂ :=
  Prod.mk.inj (finProdFinEquiv.injective (Fin.natAdd_injective (p * q) (m * p) h))

theorem idxA_ne_idxB {m p q : ℕ} (i : Fin m) (k₁ k₂ : Fin p) (j : Fin q) :
    idxA m p q i k₁ ≠ idxB m p q k₂ j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [idxA, idxB, Fin.val_castAdd, Fin.val_natAdd] at hv
  have hlt := (finProdFinEquiv (i, k₁)).isLt
  omega

theorem outIdx_injective {m q : ℕ} {i₁ i₂ : Fin m} {j₁ j₂ : Fin q}
    (h : outIdx m q i₁ j₁ = outIdx m q i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ :=
  Prod.mk.inj (finProdFinEquiv.injective h)

/-- Pack two Boolean matrices `A : Fin m → Fin p → Bool` and `B : Fin p → Fin q → Bool` into an
input vector `Fin (m * p + p * q) → Bool`. -/
@[expose] def mkBoolMatMulInput {m p q : ℕ} (A : Fin m → Fin p → Bool)
    (B : Fin p → Fin q → Bool) : Fin (m * p + p * q) → Bool :=
  Fin.append (fun idx => let (i, k) := finProdFinEquiv.symm idx; A i k)
    (fun idx => let (k, j) := finProdFinEquiv.symm idx; B k j)

@[simp] theorem mkBoolMatMulInput_idxA {m p q : ℕ} (A : Fin m → Fin p → Bool)
    (B : Fin p → Fin q → Bool) (i : Fin m) (k : Fin p) :
    mkBoolMatMulInput A B (idxA m p q i k) = A i k := by
  simp only [mkBoolMatMulInput, idxA, Fin.append_left, Equiv.symm_apply_apply]

@[simp] theorem mkBoolMatMulInput_idxB {m p q : ℕ} (A : Fin m → Fin p → Bool)
    (B : Fin p → Fin q → Bool) (k : Fin p) (j : Fin q) :
    mkBoolMatMulInput A B (idxB m p q k j) = B k j := by
  simp only [mkBoolMatMulInput, idxB, Fin.append_right, Equiv.symm_apply_apply]

/-- Every input wire `v : Fin (m * p + p * q)` is either `idxA m p q i k` or `idxB m p q k j`. -/
theorem eq_idxA_or_eq_idxB {m p q : ℕ} (v : Fin (m * p + p * q)) :
    (∃ i k, v = idxA m p q i k) ∨ (∃ k j, v = idxB m p q k j) := by
  refine Fin.addCases (fun a => Or.inl ?_) (fun b => Or.inr ?_) v
  · exact ⟨(finProdFinEquiv.symm a).1, (finProdFinEquiv.symm a).2, by
      simp only [idxA, Prod.mk.eta, Equiv.apply_symm_apply]⟩
  · exact ⟨(finProdFinEquiv.symm b).1, (finProdFinEquiv.symm b).2, by
      simp only [idxB, Prod.mk.eta, Equiv.apply_symm_apply]⟩

/-- The `m × p × q` Boolean matrix product
`(A ⊗ B)_{i, j} = ⋁_{k : Fin p} (A_{i, k} ∧ B_{k, j})`. -/
@[expose] def boolMatMulFn (m p q : ℕ) :
    (Fin (m * p + p * q) → Bool) → Fin (m * q) → Bool := fun x out =>
  let (i, j) := finProdFinEquiv.symm out
  decide (∃ k : Fin p, x (idxA m p q i k) = true ∧ x (idxB m p q k j) = true)

@[simp] theorem boolMatMulFn_outIdx {m p q : ℕ} (x : Fin (m * p + p * q) → Bool)
    (i : Fin m) (j : Fin q) :
    boolMatMulFn m p q x (outIdx m q i j) =
      decide (∃ k : Fin p, x (idxA m p q i k) = true ∧ x (idxB m p q k j) = true) := by
  simp [boolMatMulFn, outIdx]

theorem boolMatMulFn_outIdx_eq_true_iff {m p q : ℕ} (x : Fin (m * p + p * q) → Bool)
    (i : Fin m) (j : Fin q) :
    boolMatMulFn m p q x (outIdx m q i j) = true ↔
      ∃ k : Fin p, x (idxA m p q i k) = true ∧ x (idxB m p q k j) = true := by
  simp [boolMatMulFn_outIdx]

/-- Single-output schoolbook monotone circuit computing `⋁_{k < r + 1} (x (a k) ∧ x (b k))` using
exactly `r + 1` AND gates, `r` OR gates, and `0` constant gates (total size `2 * r + 1`). -/
private def innerProdCircuit {N : ℕ} :
    (r : ℕ) → (Fin (r + 1) → Fin N) → (Fin (r + 1) → Fin N) → Circuit signature N 1
  | 0, a, b =>
      { size := 1
        program := Program.empty.gate ⟨.and, ![.input (a 0), .input (b 0)]⟩
        outputs := fun _ => .gate ⟨0, by omega⟩ }
  | r + 1, a, b =>
      let prev := innerProdCircuit r (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)
      let p1 := prev.program.gate ⟨.and, ![.input (a (Fin.last (r + 1))),
        .input (b (Fin.last (r + 1)))]⟩
      let p2 := p1.gate ⟨.or, ![(prev.outputs 0).castSucc, .gate (Fin.last prev.size)]⟩
      { size := prev.size + 2
        program := p2
        outputs := fun _ => .gate (Fin.last (prev.size + 1)) }

private theorem innerProdCircuit_size {N : ℕ} (r : ℕ) (a b : Fin (r + 1) → Fin N) :
    (innerProdCircuit r a b).size = 2 * r + 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [innerProdCircuit, ih]
    omega

private theorem innerProdCircuit_andCost {N : ℕ} (r : ℕ) (a b : Fin (r + 1) → Fin N) :
    (innerProdCircuit r a b).program.cost andCost = r + 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    dsimp only [innerProdCircuit]
    rw [Program.cost_gate, Program.cost_gate, ih]
    simp

private theorem innerProdCircuit_orCost {N : ℕ} (r : ℕ) (a b : Fin (r + 1) → Fin N) :
    (innerProdCircuit r a b).program.cost orCost = r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    dsimp only [innerProdCircuit]
    rw [Program.cost_gate, Program.cost_gate, ih]
    simp

private theorem innerProdCircuit_eval {N : ℕ} (r : ℕ) (a b : Fin (r + 1) → Fin N)
    (x : Fin N → Bool) :
    (innerProdCircuit r a b).eval interpretation x 0 =
      decide (∃ k : Fin (r + 1), x (a k) = true ∧ x (b k) = true) := by
  induction r with
  | zero =>
    change (Program.empty.gate _).eval interpretation x (Fin.last 0) = _
    rw [Program.eval_gate_last]
    change (x (a 0) && x (b 0)) = decide (∃ k : Fin 1, x (a k) = true ∧ x (b k) = true)
    cases ha : x (a 0) <;> cases hb : x (b 0) <;> simp [Fin.exists_fin_one, ha, hb]
  | succ r ih =>
    let prev := innerProdCircuit r (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)
    have hprev : prev.eval interpretation x 0 =
        decide (∃ k : Fin (r + 1), x (a k.castSucc) = true ∧ x (b k.castSucc) = true) :=
      ih (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)
    have hcur : (innerProdCircuit (r + 1) a b).eval interpretation x 0 =
        (prev.eval interpretation x 0 ||
          (x (a (Fin.last (r + 1))) && x (b (Fin.last (r + 1))))) := by
      change (innerProdCircuit (r + 1) a b).program.eval interpretation x
          (Fin.last (prev.size + 1)) = _
      dsimp only [innerProdCircuit]
      rw [Program.eval_gate_last]
      change
        (Wire.elim x
          ((prev.program.gate ⟨.and, ![.input (a (Fin.last (r + 1))),
            .input (b (Fin.last (r + 1)))]⟩).eval interpretation x)
          (prev.outputs 0).castSucc ||
        Wire.elim x
          ((prev.program.gate ⟨.and, ![.input (a (Fin.last (r + 1))),
            .input (b (Fin.last (r + 1)))]⟩).eval interpretation x)
          (.gate (Fin.last prev.size))) = _
      have hL : Wire.elim x
          ((prev.program.gate ⟨.and, ![.input (a (Fin.last (r + 1))),
            .input (b (Fin.last (r + 1)))]⟩).eval interpretation x)
          (prev.outputs 0).castSucc = prev.eval interpretation x 0 := by
        simpa only [Circuit.eval, Function.comp_apply, Program.trace] using
          Program.trace_gate_castSucc prev.program _ interpretation x (prev.outputs 0)
      have hR : Wire.elim x
          ((prev.program.gate ⟨.and, ![.input (a (Fin.last (r + 1))),
            .input (b (Fin.last (r + 1)))]⟩).eval interpretation x)
          (.gate (Fin.last prev.size)) =
            (x (a (Fin.last (r + 1))) && x (b (Fin.last (r + 1)))) := by
        simp only [Wire.elim_gate, Program.eval_gate_last]
        rfl
      rw [hL, hR]
    rw [hcur, hprev]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Fin.exists_fin_succ']

/-- Explicit schoolbook monotone circuit computing `boolMatMulFn m p q` (`0 < p`) with exactly
`m * p * q` AND gates, `m * q * (p - 1)` OR gates, `0` constant gates, and total size
`m * q * (2 * p - 1)`. -/
def boolMatMulCircuit (m p q : ℕ) (hp : 0 < p) :
    Circuit signature (m * p + p * q) (m * q) :=
  Circuit.pi fun out =>
    let (i, j) := finProdFinEquiv.symm out
    innerProdCircuit (p - 1)
      (fun k => idxA m p q i (k.cast (Nat.sub_add_cancel hp)))
      (fun k => idxB m p q (k.cast (Nat.sub_add_cancel hp)) j)

theorem boolMatMulCircuit_size (m p q : ℕ) (hp : 0 < p) :
    (boolMatMulCircuit m p q hp).size = m * q * (2 * p - 1) := by
  unfold boolMatMulCircuit
  rw [Circuit.size_pi]
  have hterm : ∀ out : Fin (m * q),
      (innerProdCircuit (p - 1)
        (fun k => idxA m p q (finProdFinEquiv.symm out).1 (k.cast (Nat.sub_add_cancel hp)))
        (fun k => idxB m p q (k.cast (Nat.sub_add_cancel hp)) (finProdFinEquiv.symm out).2)).size =
        2 * p - 1 := by
    intro out
    rw [innerProdCircuit_size]
    omega
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem boolMatMulCircuit_andCost (m p q : ℕ) (hp : 0 < p) :
    (boolMatMulCircuit m p q hp).program.cost andCost = m * p * q := by
  unfold boolMatMulCircuit
  rw [Circuit.cost_program_pi]
  have hterm : ∀ out : Fin (m * q),
      (innerProdCircuit (p - 1)
        (fun k => idxA m p q (finProdFinEquiv.symm out).1 (k.cast (Nat.sub_add_cancel hp)))
        (fun k => idxB m p q (k.cast (Nat.sub_add_cancel hp))
          (finProdFinEquiv.symm out).2)).program.cost andCost = p := by
    intro out
    rw [innerProdCircuit_andCost]
    omega
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

theorem boolMatMulCircuit_orCost (m p q : ℕ) (hp : 0 < p) :
    (boolMatMulCircuit m p q hp).program.cost orCost = m * q * (p - 1) := by
  unfold boolMatMulCircuit
  rw [Circuit.cost_program_pi]
  have hterm : ∀ out : Fin (m * q),
      (innerProdCircuit (p - 1)
        (fun k => idxA m p q (finProdFinEquiv.symm out).1 (k.cast (Nat.sub_add_cancel hp)))
        (fun k => idxB m p q (k.cast (Nat.sub_add_cancel hp))
          (finProdFinEquiv.symm out).2)).program.cost orCost = p - 1 := by
    intro out
    exact innerProdCircuit_orCost _ _ _
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem boolMatMulCircuit_binaryCost (m p q : ℕ) (hp : 0 < p) :
    (boolMatMulCircuit m p q hp).program.cost binaryCost = m * q * (2 * p - 1) := by
  rw [← Circuit.cost_andCost_add_cost_orCost, boolMatMulCircuit_andCost, boolMatMulCircuit_orCost]
  cases p with
  | zero => exact absurd hp (lt_irrefl 0)
  | succ p' =>
    simp only [Nat.add_sub_cancel]
    have h2 : 2 * (p' + 1) - 1 = (p' + 1) + p' := by omega
    rw [h2]
    ring

theorem boolMatMulCircuit_computes (m p q : ℕ) (hp : 0 < p) :
    (boolMatMulCircuit m p q hp).Computes interpretation (boolMatMulFn m p q) := by
  intro x
  funext out
  unfold boolMatMulCircuit
  rw [Circuit.eval_pi]
  dsimp only [boolMatMulFn]
  rw [innerProdCircuit_eval]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k.cast (Nat.sub_add_cancel hp), hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k.cast (Nat.sub_add_cancel hp).symm, by simpa using hk⟩

/-- Upper bound: the monotone circuit complexity of `m × p × q` Boolean matrix multiplication
(`0 < p`) is at most `m * q * (2 * p - 1)`. -/
theorem ecomplexity_boolMatMulFn_le (m p q : ℕ) (hp : 0 < p) :
    ecomplexity interpretation (boolMatMulFn m p q) ≤ (m * q * (2 * p - 1) : ℕ) := by
  rw [← boolMatMulCircuit_size m p q hp]
  exact ecomplexity_le_of_computes
    (boolMatMulCircuit m p q hp) (boolMatMulCircuit_computes m p q hp)

end MatrixMult

end Cslib.Circuits.Monotone
