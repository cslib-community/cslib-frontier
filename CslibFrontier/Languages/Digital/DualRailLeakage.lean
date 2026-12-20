/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.DualRail
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The switching leakage of a WDDL netlist

Two declared leakage models for the supply current of a clocked netlist, and what the switching
theorem of `CslibFrontier.Languages.Digital.DualRail` gives for a WDDL netlist under each.
Both models are *declared*: they are assumptions about the silicon, not consequences of the
netlist, and whether they hold is a measurement question.

* **The switching-count model**: the charge drawn in a cycle is a function `f` of the number of
  wires that rise `0 → 1` in the cycle. In a WDDL netlist with valid dual-rail inputs and state
  this number is the number of pairs (`Cslib.Digital.DualRailNetlist.card_risingWires`), so the
  charge `f (number of pairs)` does not depend on the data.
* **The capacitive model**: a wire `w` with load capacitance `C w`, rising to the supply voltage
  `V`, draws the energy `C w * V ^ 2` from the supply (`Cslib.Digital.switchingEnergy`). With the
  capacitances in a declared box `[Cmin, Cmax]`, the energy of the evaluation phase of a WDDL
  netlist changes by at most `(Cmax - Cmin) * V ^ 2` per pair between any two data values
  (`Cslib.Digital.DualRailNetlist.abs_sub_switchingEnergy_le`); with matched rails,
  `C p.t = C p.f` for every pair, it does not change at all. This is the data-dependent part of
  the current that a bound on the leakage source needs. Tiri and Verbauwhede name the matched
  loads as the second condition for data-independent power ([TiriVerbauwhede2004], §4).

## Main definitions

* `Cslib.Digital.switchingEnergy`.

## Main results

* `Cslib.Digital.DualRailNetlist.abs_sub_switchingEnergy_le_sum`: the energy difference is at
  most the sum of `|C p.t - C p.f| * V ^ 2` over the pairs.
* `Cslib.Digital.DualRailNetlist.abs_sub_switchingEnergy_le`: with capacitances in `[Cmin, Cmax]`,
  it is at most `(number of pairs) * (Cmax - Cmin) * V ^ 2`.
* `Cslib.Digital.DualRailNetlist.sum_abs_sub_mul_le_of_box`: the capacitance box, pair by pair,
  at any nonnegative scale.

## References

* [K. Tiri, I. Verbauwhede, *A Logic Level Design Methodology for a Secure DPA Resistant ASIC or
  FPGA Implementation*, §4][TiriVerbauwhede2004]
-/

@[expose] public section

namespace Cslib.Digital

/-- **The capacitive switching model** (declared): the energy drawn from the supply at voltage
`V` when the first `n` wires go from the values `before` to the values `after`, with load
capacitance `C w` on wire `w`: `C w * V ^ 2` for every rising wire. -/
def switchingEnergy {K : Type*} [Semiring K] (C : ℕ → K) (V : K) (n : ℕ)
    (before after : List Bool) : K :=
  ∑ w ∈ risingWires n before after, C w * V ^ 2

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem abs_sum_map_sub_le {α : Type*} (l : List α) (f g b : α → K)
    (h : ∀ a ∈ l, |f a - g a| ≤ b a) :
    |(l.map f).sum - (l.map g).sum| ≤ (l.map b).sum := by
  simp only [← List.ofFn_getElem_eq_map, List.sum_ofFn, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => h _ (List.getElem_mem _))

namespace DualRailNetlist

variable {D : DualRailNetlist}

/-- **The data-dependent energy of a WDDL netlist, pair by pair**: between two valid dual-rail
data values, the energy of the evaluation phase changes by at most `|C p.t - C p.f| * V ^ 2`
summed over the pairs. -/
theorem abs_sub_switchingEnergy_le_sum (h : D.isWDDL = true) {u u' : BitString D.netlist.inputs}
    {x x' : BitString D.netlist.regs} (hu : D.InputsValid u) (hx : D.StateValid x)
    (hu' : D.InputsValid u') (hx' : D.StateValid x') (C : ℕ → K) (V : K) :
    |switchingEnergy C V D.netlist.signalCount D.netlist.precharge (D.netlist.signals u x) -
        switchingEnergy C V D.netlist.signalCount D.netlist.precharge
          (D.netlist.signals u' x')| ≤
      (D.pairs.map fun p => |C p.t - C p.f| * V ^ 2).sum := by
  rw [switchingEnergy, switchingEnergy, sum_risingWires h hu hx, sum_risingWires h hu' hx']
  refine abs_sum_map_sub_le _ _ _ _ fun p _ => ?_
  have hV : 0 ≤ V ^ 2 := sq_nonneg V
  split_ifs
  all_goals first
    | (simp only [sub_self, abs_zero]; positivity)
    | (rw [← sub_mul, abs_mul, abs_of_nonneg hV]; done)
    | rw [← sub_mul, abs_mul, abs_of_nonneg hV, abs_sub_comm]

/-- **The capacitance box, pair by pair**: with every load capacitance of a WDDL netlist in
`[Cmin, Cmax]`, the mismatches `|C p.t - C p.f|` of the pairs, scaled by `s ≥ 0`, sum to at most
`(number of pairs) * (Cmax - Cmin) * s`. The energy bound below takes `s = V ^ 2`; the bound on
the charge, and so on the supply current, takes `s = V`. -/
theorem sum_abs_sub_mul_le_of_box (h : D.isWDDL = true) {C : ℕ → K} {Cmin Cmax : K}
    (hC : ∀ w < D.netlist.signalCount, Cmin ≤ C w ∧ C w ≤ Cmax) {s : K} (hs : 0 ≤ s) :
    (D.pairs.map fun p => |C p.t - C p.f| * s).sum ≤ D.pairs.length * (Cmax - Cmin) * s := by
  calc (D.pairs.map fun p => |C p.t - C p.f| * s).sum
      ≤ (D.pairs.map fun _ => (Cmax - Cmin) * s).sum := List.sum_le_sum fun p hp => by
        obtain ⟨ht, hf⟩ := lt_signalCount h hp
        refine mul_le_mul_of_nonneg_right (abs_sub_le_iff.2 ⟨?_, ?_⟩) hs <;>
          linarith [hC _ ht, hC _ hf]
    _ = D.pairs.length * (Cmax - Cmin) * s := by
      rw [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_assoc]

/-- **The data-dependent energy of a WDDL netlist**: with every load capacitance in the declared
box `[Cmin, Cmax]`, the energy of the evaluation phase changes by at most
`(number of pairs) * (Cmax - Cmin) * V ^ 2` between any two valid dual-rail data values. -/
theorem abs_sub_switchingEnergy_le (h : D.isWDDL = true) {u u' : BitString D.netlist.inputs}
    {x x' : BitString D.netlist.regs} (hu : D.InputsValid u) (hx : D.StateValid x)
    (hu' : D.InputsValid u') (hx' : D.StateValid x') {C : ℕ → K} {Cmin Cmax : K}
    (hC : ∀ w < D.netlist.signalCount, Cmin ≤ C w ∧ C w ≤ Cmax) (V : K) :
    |switchingEnergy C V D.netlist.signalCount D.netlist.precharge (D.netlist.signals u x) -
        switchingEnergy C V D.netlist.signalCount D.netlist.precharge
          (D.netlist.signals u' x')| ≤
      D.pairs.length * (Cmax - Cmin) * V ^ 2 :=
  (abs_sub_switchingEnergy_le_sum h hu hx hu' hx' C V).trans
    (sum_abs_sub_mul_le_of_box h hC (sq_nonneg V))

end DualRailNetlist

end Cslib.Digital
