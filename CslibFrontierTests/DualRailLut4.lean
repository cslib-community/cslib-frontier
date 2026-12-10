/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

-- `import all` reads the netlist fixture of `CslibFrontierTests.DigitalLut4`, which that test
-- module keeps private.
import all CslibFrontierTests.DigitalLut4
import CslibFrontier.Languages.Digital.DualRailDeclared

/-! # Tests for WDDL on lookup tables

The client is the dual-rail `XOR` of `CslibFrontierTests.DigitalLut4`, as Yosys maps it to two
iCE40 lookup tables that read the same four input rails, with the rail pairs
`(at, af)`, `(bt, bf)`, `(yt, yf)` and `(xt, xf)`.

* **It is a WDDL netlist** (`wddlXor_isWDDL`): `(xt, xf)` is a lookup-table pair, both tables
  are positive, and `(yt, yf)` is a differential register.
* **Rejections**: with the true-rail table on both rails the pair is not dual
  (`notDual_not_isWDDL`; swapping the two tables instead gives the dual-rail `XNOR`, which is
  again WDDL); a table that is `1` on the all-zero operands is not positive
  (`nonPositive_not_isWDDL`); a table that reads a wire on no rail is not a lookup-table pair
  (`unpaired_not_isWDDL`).
* **The switching theorem applies**: on valid dual-rail data exactly four wires rise per cycle,
  and through `Cslib.Digital.DualRailNetlist.toDeclared` the supply currents on two runs differ
  by at most `4 · 0.2 fF · 1 V · 2 · 10⁸ s⁻¹ = 0.16 µA` (`xorCurrent_sub_le`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DualRailLut4

open Cslib Cslib.Digital CslibFrontierTests.DigitalLut4

/-- The dual-rail `XOR` with its rail pairs. -/
abbrev wddlXorDR : DualRailNetlist where
  netlist := wddlXor
  pairs := [⟨0, 1⟩, ⟨2, 3⟩, ⟨4, 5⟩, ⟨6, 7⟩]

/-- **The dual-rail `XOR` on lookup tables is a WDDL netlist.** -/
theorem wddlXor_isWDDL : wddlXorDR.isWDDL = true := by decide +kernel

/-- With the true-rail table on both rails, the pair is not dual. -/
theorem notDual_not_isWDDL :
    ({ wddlXorDR with netlist := { wddlXor with gates :=
      [(.lut4 0xEAC0#16, [3, 2, 1, 0]), (.lut4 0xEAC0#16, [3, 2, 1, 0])] } } :
      DualRailNetlist).isWDDL = false := by
  decide +kernel

/-- A table that is `1` on the all-zero operands is not positive. -/
theorem nonPositive_not_isWDDL :
    ({ wddlXorDR with netlist := { wddlXor with gates :=
      [(.lut4 0xEAC1#16, [3, 2, 1, 0]), (.lut4 0xFCA8#16, [3, 2, 1, 0])] } } :
      DualRailNetlist).isWDDL = false := by
  decide +kernel

/-- A table that reads a wire on no rail is not a lookup-table pair: without the pair
`(bt, bf)`, the tables read unpaired wires. -/
theorem unpaired_not_isWDDL :
    ({ wddlXorDR with pairs := [⟨0, 1⟩, ⟨4, 5⟩, ⟨6, 7⟩] } : DualRailNetlist).isWDDL = false := by
  decide +kernel

/-- Valid dual-rail inputs: `(a, !a)` and `(b, !b)`. -/
theorem inputsValid (a b : Bool) : wddlXorDR.InputsValid ![a, !a, b, !b] := by
  intro p hp _ _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp_all

/-- A valid dual-rail state: `(y, !y)`. -/
theorem stateValid (y : Bool) : wddlXorDR.StateValid ![y, !y] := by
  simp only [DualRailNetlist.StateValid]
  revert y
  decide +kernel

/-- **Exactly four wires rise per cycle**, one per pair, on every valid data. -/
example (a b y : Bool) :
    (risingWires wddlXorDR.netlist.signalCount wddlXorDR.netlist.precharge
      (wddlXorDR.netlist.signals ![a, !a, b, !b] ![y, !y])).card = 4 :=
  DualRailNetlist.card_risingWires wddlXor_isWDDL (inputsValid a b) (stateValid y)

/-- The dual-rail `XOR` as a declared dual-rail implementation, at `100 MHz` on a `1 V` rail with
the triangular pulse of width `10 ns`. -/
noncomputable def xorDecl (C : ℕ → ℝ) (K : ℕ) : DeclaredDualRail wddlXorDR.ValidRun :=
  wddlXorDR.toDeclared wddlXor_isWDDL C zero_le_one (trianglePulse (1 / 10 ^ 8)) (1 / 10 ^ 8) K
    (sum_abs_trianglePulse_le (by norm_num) K)

/-- **The data-dependent current of the dual-rail `XOR`**: with load capacitances in
`[0.9 fF, 1.1 fF]`, two runs draw supply currents within `0.16 µA` at every time. -/
theorem xorCurrent_sub_le {C : ℕ → ℝ} (hC : ∀ w, 9 / 10 ^ 16 ≤ C w ∧ C w ≤ 11 / 10 ^ 16)
    (K : ℕ) (r r' : wddlXorDR.ValidRun) (t : ℝ) :
    |(xorDecl C K).current r t - (xorDecl C K).current r' t| ≤ 1 / 6250000 := by
  refine ((xorDecl C K).abs_current_sub_le (Cmin := 9 / 10 ^ 16) (Cmax := 11 / 10 ^ 16)
    (fun j b => ?_) r r' t).trans_eq ?_
  · cases b
    · exact hC _
    · exact hC _
  · simp only [xorDecl, DualRailNetlist.toDeclared, show wddlXorDR.pairs.length = 4 from rfl]
    norm_num

end CslibFrontierTests.DualRailLut4
