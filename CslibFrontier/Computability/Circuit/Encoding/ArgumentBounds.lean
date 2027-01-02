/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Encoding.Basic
import CslibFrontier.Computability.Circuit.Program
import Mathlib.Algebra.BigOperators.Fin

/-!
# Wire numbers and fan-in in circuit codes

`Program.code_arguments_lt` bounds each wire number. The length of an argument list counts
input positions, including repeated uses of the same wire. `Program.fanInAtMost_iff_code_all`
checks this count gate by gate and `Circuit.sum_code_lengths` adds it over all gates.
-/

public section

namespace Cslib.Circuits

/-- Every argument number in the program's code names an input or gate. -/
theorem Program.code_arguments_lt {σ : Signature} {n k : ℕ} (p : Program σ n k) :
    ∀ gate ∈ p.code, ∀ j ∈ gate.2, j < n + p.code.length := by
  rw [p.length_code, p.code_eq_ofFn_lines, List.forall_mem_ofFn_iff]
  exact fun i => List.forall_mem_ofFn_iff.mpr fun j => ((p.lines i).wires j).toNat_lt

/-- A program has fan-in at most `r` exactly when every coded argument list passes the length
check, including those of gates that do not feed an output. -/
theorem Program.fanInAtMost_iff_code_all {σ : Signature} {n k r : ℕ} {p : Program σ n k} :
    p.FanInAtMost r ↔ p.code.all (fun g => decide (g.2.length ≤ r)) = true := by
  simp only [Program.fanInAtMost_iff, Program.code_eq_ofFn_lines, List.all_eq_true,
    decide_eq_true_eq, List.forall_mem_ofFn_iff, Line.length_code_snd]

/-- The argument lists in a circuit's code count one entry per gate input position. -/
theorem Circuit.sum_code_lengths {σ : Signature} {n m : ℕ} (c : Circuit σ n m) :
    (c.code.1.map fun g => g.2.length).sum = ∑ i, σ.Arity (c.program.lines i).op := by
  simp only [Circuit.code, Program.code_eq_ofFn_lines, List.map_ofFn, Function.comp_def,
    Line.length_code_snd, List.sum_ofFn]

end Cslib.Circuits
