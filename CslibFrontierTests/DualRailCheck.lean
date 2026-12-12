/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Digital.DualRailCheck
import CslibFrontier.Languages.Digital.DualRailDeclared

/-! # Tests for the WDDL check of large netlists: a benchmark of 10000 lookup tables

The client is a synthetic netlist of the size of a dual-rail AES core on an iCE40 FPGA: a chain
of `5000` dual-rail `XOR` cells, each the two lookup tables that Yosys gives a dual-rail `XOR`
(`CslibFrontierTests.DigitalLut4`), so `10000` lookup tables. Cell `k` computes
`x (k + 1) = x k ⊕ b` from the dual-rail input `b` and the output of the previous cell
(`x 0` is the dual-rail input `a`), and a differential register holds the last output. The
signals are in the canonical numbering of `Cslib.Digital.Netlist.canonicalDualRail`: the inputs
`a` and `b` are pairs `0` and `1`, the register pair `2`, and cell `k` pair `k + 3`.

* **The check in pieces.** The gates are checked in ten pieces of `500` cells, each by
  `decide +kernel` in its own declaration, and put together by
  `Cslib.Digital.gatesCheck_append`; the head of the check (inputs, flip-flops) is decided
  directly. Time (measured on the development machine, one core): about `5 s` per piece of `1000`
  lookup tables, so about `50 s` for the whole netlist, in under `3 GB`. A single
  `decide +kernel` over all `10000` tables takes about the same time but between `8` and `14 GB`
  of memory, hence the pieces.
* **Soundness**: the chain with its canonical pairs is a WDDL netlist (`chain_isWDDL`), so the
  declared current model applies: with load capacitances in `[0.9 fF, 1.1 fF]`, `1 V` and the
  triangular pulse of width `10 ns`, two runs draw supply currents within
  `5003 · 0.2 fF · 1 V · 2 · 10⁸ s⁻¹ ≈ 0.2 mA` (`chainCurrent_sub_le`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DualRailCheck

open Cslib Cslib.Digital

/-- Cell `k`: the two lookup tables of a dual-rail `XOR` of the input `b` (pair `1`) and the
output of cell `k - 1` (pair `k + 2`), or of the input `a` (pair `0`) for `k = 0`. -/
def cell (k : ℕ) : List (Op × List ℕ) :=
  let t := if k = 0 then 0 else 2 * (k + 2)
  [(.lut4 0xEAC0#16, [3, 2, t + 1, t]), (.lut4 0xFCA8#16, [3, 2, t + 1, t])]

/-- The cells `a` to `a + m - 1`. -/
def cells (a m : ℕ) : List (Op × List ℕ) := (List.range' a m).flatMap cell

/-- The chain of `n ≥ 1` cells, with the last output in a differential register. -/
def chain (n : ℕ) : Netlist where
  inputs := 4
  next := [2 * (n + 2), 2 * (n + 2) + 1]
  gates := cells 0 n

theorem length_cells (a m : ℕ) : (cells a m).length = 2 * m := by
  simp [cells, cell, List.length_flatMap, Nat.mul_comm]

theorem cells_add (a m m' : ℕ) : cells a (m + m') = cells a m ++ cells (a + m) m' := by
  rw [cells, cells, cells, ← List.flatMap_append, List.range'_append_1]

/-! The ten pieces, each checked in its own declaration. -/

theorem piece0 : gatesCheck 5003 6 0 (cells 0 500) = true := by decide +kernel
theorem piece1 : gatesCheck 5003 6 500 (cells 500 500) = true := by decide +kernel
theorem piece2 : gatesCheck 5003 6 1000 (cells 1000 500) = true := by decide +kernel
theorem piece3 : gatesCheck 5003 6 1500 (cells 1500 500) = true := by decide +kernel
theorem piece4 : gatesCheck 5003 6 2000 (cells 2000 500) = true := by decide +kernel
theorem piece5 : gatesCheck 5003 6 2500 (cells 2500 500) = true := by decide +kernel
theorem piece6 : gatesCheck 5003 6 3000 (cells 3000 500) = true := by decide +kernel
theorem piece7 : gatesCheck 5003 6 3500 (cells 3500 500) = true := by decide +kernel
theorem piece8 : gatesCheck 5003 6 4000 (cells 4000 500) = true := by decide +kernel
theorem piece9 : gatesCheck 5003 6 4500 (cells 4500 500) = true := by decide +kernel

/-- The pieces. -/
theorem piece : ∀ i < 10, gatesCheck 5003 6 (500 * i) (cells (500 * i) 500) = true
  | 0, _ => piece0
  | 1, _ => piece1
  | 2, _ => piece2
  | 3, _ => piece3
  | 4, _ => piece4
  | 5, _ => piece5
  | 6, _ => piece6
  | 7, _ => piece7
  | 8, _ => piece8
  | 9, _ => piece9

/-- The pieces put together. -/
theorem gatesCheck_cells : ∀ j ≤ 10, gatesCheck 5003 6 0 (cells 0 (500 * j)) = true
  | 0, _ => rfl
  | j + 1, hj => by
    rw [show 500 * (j + 1) = 500 * j + 500 by ring, cells_add, zero_add]
    exact gatesCheck_append (k' := 500 * j) (gatesCheck_cells j (by omega)) (piece j (by omega))
      (by rw [length_cells]; ring)

/-- **The check accepts the chain of `5000` cells.** -/
theorem chain_wddlCheck : (chain 5000).wddlCheck = true := by
  have hn : (chain 5000).signalCount = 10006 := by
    simp [chain, Netlist.signalCount, Netlist.regs, length_cells]
  simp only [Netlist.wddlCheck, hn, Bool.and_eq_true]
  exact ⟨⟨⟨by decide, by decide⟩, by decide⟩, gatesCheck_cells 10 le_rfl⟩

/-- **The chain is a WDDL netlist**, with its canonical pairs. -/
theorem chain_isWDDL : (chain 5000).canonicalDualRail.isWDDL = true :=
  Netlist.isWDDL_of_wddlCheck chain_wddlCheck

/-- The chain has `5003` canonical pairs. -/
theorem chain_pairs_length : (chain 5000).canonicalDualRail.pairs.length = 5003 := by
  simp [Netlist.canonicalDualRail, canonicalPairs, chain, Netlist.signalCount, Netlist.regs,
    length_cells]

/-- The chain as a declared dual-rail implementation, at `100 MHz` on a `1 V` rail with the
triangular pulse of width `10 ns`. -/
noncomputable def chainDecl (C : ℕ → ℝ) (K : ℕ) :
    DeclaredDualRail (chain 5000).canonicalDualRail.ValidRun :=
  (chain 5000).canonicalDualRail.toDeclared chain_isWDDL C zero_le_one
    (trianglePulse (1 / 10 ^ 8)) (1 / 10 ^ 8) K (sum_abs_trianglePulse_le (by norm_num) K)

/-- **The data-dependent current of the chain**: with load capacitances in `[0.9 fF, 1.1 fF]`,
two runs draw supply currents within `5003 · 0.2 fF · 1 V · 2 · 10⁸ s⁻¹ = 0.20012 mA`. -/
theorem chainCurrent_sub_le {C : ℕ → ℝ} (hC : ∀ w, 9 / 10 ^ 16 ≤ C w ∧ C w ≤ 11 / 10 ^ 16)
    (K : ℕ) (r r' : (chain 5000).canonicalDualRail.ValidRun) (t : ℝ) :
    |(chainDecl C K).current r t - (chainDecl C K).current r' t| ≤ 5003 / 25000000 := by
  refine ((chainDecl C K).abs_current_sub_le (Cmin := 9 / 10 ^ 16) (Cmax := 11 / 10 ^ 16)
    (fun j b => ?_) r r' t).trans_eq ?_
  · cases b
    · exact hC _
    · exact hC _
  · simp only [chainDecl, DualRailNetlist.toDeclared, chain_pairs_length]
    norm_num

end CslibFrontierTests.DualRailCheck
