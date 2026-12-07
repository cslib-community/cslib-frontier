/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.RangeAvoidance
public import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD

/-!
# Syntactic Locality and Circuit Bridges for Range Avoidance

This module extends the canonical circuit Range Avoidance API in
`CslibFrontier.Computability.Complexity.Classes.RangeAvoidance` (`RangeAvoidanceData`,
`RangeAvoidanceInstance`, `RangeAvoidance`) with encoding-length bounds, evaluation bridges, and
syntactic `t`-locality (`NC⁰_t`) / `2`-locality (`NC⁰₂`) predicates used by
`CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.TwoLocal` and
`CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.LocalPRGCellProbe`
[Korten2021], [GuruswamiLyuWang2022]:

* `Cslib.Complexity.RangeAvoidanceInstance.evalCircuitOutputs_eq_toCircuit` and
  `Cslib.Complexity.RangeAvoidance_iff_evalCircuitOutputs`: exact agreement between raw circuit
  output evaluation `evalCircuitOutputs` and the canonical `RangeAvoidance` relation.
* `Cslib.Complexity.coneInputsCap`, `Cslib.Complexity.RangeAvoidanceData.IsKLocal`: capped forward
  backward-cone computation deciding syntactic `t`-locality (`NC⁰_t`).
* `Cslib.Complexity.coneInputs`, `Cslib.Complexity.RangeAvoidanceData.IsTwoLocal`: specialization
  at `t = 2` (`NC⁰₂`), proved definitionally compatible with `IsKLocal 2`
  (`RangeAvoidanceData.isKLocal_two_iff_isTwoLocal`).

## References

* [O. Korten, *The Hardest Explicit Construction*][Korten2021]
* [V. Guruswami, X. Lyu, X. Wang, *Range Avoidance for Low-Depth Circuits and Connections to
  Pseudorandomness*][GuruswamiLyuWang2022]
-/

public section

namespace Cslib.Complexity

open Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### Encoding-length lower bounds and evaluation bridges -/

/-- Encoding-length lower bound for `RangeAvoidanceData.inputLen`. -/
theorem RangeAvoidanceData.inputLen_le_length_enc (d : RangeAvoidanceData) :
    d.inputLen ≤ (encRangeAvoidanceData d).length := by
  enc_len [encRangeAvoidanceData_apply]

/-- Encoding-length lower bound for `RangeAvoidanceData.outputLen`. -/
theorem RangeAvoidanceData.outputLen_le_length_enc (d : RangeAvoidanceData) :
    d.outputLen ≤ (encRangeAvoidanceData d).length := by
  enc_len [encRangeAvoidanceData_apply]

/-- Encoding-length lower bound for the gate list of `RangeAvoidanceData`. -/
theorem RangeAvoidanceData.gates_length_le_length_enc (d : RangeAvoidanceData) :
    d.code.1.length ≤ (encRangeAvoidanceData d).length := by
  have h1 : d.code.1.length ≤ (encList (Circuit.encGate Boolean.encOp) d.code.1).length :=
    SizedListEncoding.length_le (encA := Circuit.encGate Boolean.encOp)
      (encL := encList (Circuit.encGate Boolean.encOp)) d.code.1
  enc_len [encRangeAvoidanceData_apply, encCode]

/-- On an admitted `RangeAvoidanceInstance`, `evalCircuitOutputs` agrees with typed circuit
evaluation `a.toCircuit.eval`. -/
theorem RangeAvoidanceInstance.evalCircuitOutputs_eq_toCircuit (a : RangeAvoidanceInstance)
    (x : BitString a.val.inputLen) :
    evalCircuitOutputs a.val.code (List.ofFn x) =
      List.ofFn (a.toCircuit.eval Boolean.interpretation x) := by
  rw [← a.code_toCircuit, evalCircuitOutputs_code]

/-- On an admitted `RangeAvoidanceInstance`, `RangeAvoidance a y` holds iff `y` has length
`a.val.outputLen` and lies outside the range of `evalCircuitOutputs a.val.code`. -/
theorem RangeAvoidance_iff_evalCircuitOutputs (a : RangeAvoidanceInstance) (y : List Bool) :
    RangeAvoidance a y ↔
      y.length = a.val.outputLen ∧
        ∀ x : BitString a.val.inputLen, evalCircuitOutputs a.val.code (List.ofFn x) ≠ y := by
  rw [RangeAvoidance_iff_toCircuit]
  simp only [a.evalCircuitOutputs_eq_toCircuit]

/-! ### Syntactic `t`-locality (`NC⁰_t`) and `2`-locality (`NC⁰₂`) -/

/-- Insert `x` into a deduplicated list of length capped at `cap`. -/
@[expose] def insertCap (cap : ℕ) (acc : List ℕ) (x : ℕ) : List ℕ :=
  if x ∈ acc then acc
  else if acc.length < cap then acc ++ [x]
  else acc

/-- Union of two lists, deduplicated and capped at length `cap`. -/
@[expose] def unionCap (cap : ℕ) (a b : List ℕ) : List ℕ :=
  b.foldl (insertCap cap) a

/-- Forward syntactic input-cone table capped at length `cap` (set `cap = t + 1` to decide
`≤ t` input wires per output). -/
@[expose] def coneInputsCap (cap n : ℕ) (gates : List (Boolean.Op × List ℕ)) : List (List ℕ) :=
  gates.foldl
    (fun tbl g =>
      let cone := g.2.foldl (fun acc w => unionCap cap acc (tbl.getD w [])) []
      tbl ++ [cone])
    ((List.range n).map fun i => [i])

/-- **Syntactic `t`-locality (`NC⁰_t`):** every output wire of `d` has at most `t` input wires in
its backward DAG cone (computed with cap `t + 1`). -/
@[expose] def RangeAvoidanceData.IsKLocal (t : ℕ) (d : RangeAvoidanceData) : Prop :=
  ∀ o ∈ d.code.2, ((coneInputsCap (t + 1) d.inputLen d.code.1).getD o []).length ≤ t

/-- Insert `x` into a deduplicated list of length capped at `3`. -/
@[expose] def insertCap3 (acc : List ℕ) (x : ℕ) : List ℕ :=
  insertCap 3 acc x

/-- Union of two lists, deduplicated and capped at length `3`. -/
@[expose] def unionCap3 (a b : List ℕ) : List ℕ :=
  unionCap 3 a b

/-- Forward syntactic input-cone table: entry `w` lists the input wires `< n` reachable in the
backward cone of wire `w`, capped at length `3` (sufficient to decide `≤ 2` inputs). -/
@[expose] def coneInputs (n : ℕ) (gates : List (Boolean.Op × List ℕ)) : List (List ℕ) :=
  coneInputsCap 3 n gates

/-- **Syntactic 2-locality (`NC⁰₂`)**: every output wire of `d` has at most `2` input wires in its
backward DAG cone. This covers arbitrary 2-local Boolean functions (`XOR`, `AND`, `OR`, `NAND`,
constants, projections) represented by De Morgan circuits whose outputs each touch at most two
inputs. -/
@[expose] def RangeAvoidanceData.IsTwoLocal (d : RangeAvoidanceData) : Prop :=
  ∀ o ∈ d.code.2, ((coneInputs d.inputLen d.code.1).getD o []).length ≤ 2

/-- Exact compatibility between `RangeAvoidanceData.IsKLocal 2` and
`RangeAvoidanceData.IsTwoLocal`. -/
theorem RangeAvoidanceData.isKLocal_two_iff_isTwoLocal (d : RangeAvoidanceData) :
    d.IsKLocal 2 ↔ d.IsTwoLocal :=
  Iff.rfl

end Cslib.Complexity
