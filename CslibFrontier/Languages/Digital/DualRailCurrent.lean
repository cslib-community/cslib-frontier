/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.Cone
public import CslibFrontier.Languages.Digital.DualRailLeakage
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The data-dependent supply current of a WDDL netlist

A bound `I` on the data-dependent part of the supply current of a WDDL netlist, at every time, in
the form that the attenuation theorem `LTISystem.IsSolutionOn.abs_output_sub_apply_le_of_single`
takes as its input: two load currents, continuous in time, that differ by at most `I`.

**The current model** (declared). The netlist runs over cycles of period `T`. In cycle `k`, the
wires that rise `0 → 1` from the precharge phase to the evaluation phase each draw the charge
`C w * V` from the supply at voltage `V` (`Cslib.Digital.switchingCharge`, the charge of the
capacitive model of `Cslib.Digital.switchingEnergy`). The charge `Q k` of cycle `k` is drawn with
a declared pulse shape `p`, so the supply current is the pulse train
  `i (t) = ∑ k < K, Q k * p (t - k T)`
(`Cslib.Digital.pulseTrain`, `Cslib.Digital.Netlist.supplyCurrent`). This is the model
`I(t) = Σₖ f(HDₖ) p(t − kT)` of the leakage-source milestone of the side-channel issue, with the
switching-count function `f` replaced by the capacitive charge. In the declared model `p` has
integral `1`, so that `Q k` is the charge of the cycle; the bounds below do not use this. The
supply voltage `V` is a declared constant, the same for every cycle and every data value: a
supply droop that depends on the data is outside the model. Glitches and the arrival times of
the wires within a cycle are outside it too (one pulse shape for all wires): the settled-value
semantics of `Cslib.Digital.DualRail` has no timing, and the model is "glitch-free under
declared timing".

**The data-dependent part** of the current is the difference `i₀ (t) - i₁ (t)` of the currents of
two runs of the same netlist, with the same capacitances, voltage and pulse, from two data values
(two input sequences and initial states). In a WDDL netlist with valid dual-rail inputs and
state, exactly one rail of each pair rises in every cycle, so the charges of a cycle differ by at
most `∑ pairs |C p.t - C p.f| * V` (`Cslib.Digital.DualRailNetlist.abs_sub_switchingCharge_le_sum`).
Hence (`Cslib.Digital.DualRailNetlist.abs_sub_supplyCurrent_le_sum`)
  `|i₀ (t) - i₁ (t)| ≤ (∑ pairs |C p.t - C p.f| * V) * P`
whenever `P` bounds the overlap sum `∑ k < K, |p (t - k T)|`. A pulse that vanishes outside one
cycle `[0, T)` and is at most `P` in absolute value overlaps no other cycle's pulse, so the
overlap sum is at most `P` (`Cslib.Digital.sum_abs_comp_sub_mul_le_of_support`). With the
capacitances in a declared box `[Cmin, Cmax]` the bound is
`(number of pairs) * (Cmax - Cmin) * V * P`
(`Cslib.Digital.DualRailNetlist.abs_sub_supplyCurrent_le`). A continuous pulse gives a continuous
current (`Cslib.Digital.continuous_pulseTrain`), as the attenuation theorem needs; a rectangular
pulse is not continuous.

## Main definitions

* `Cslib.Digital.switchingCharge`, `Cslib.Digital.pulseTrain`,
  `Cslib.Digital.Netlist.supplyCurrent`.

## Main results

* `Cslib.Digital.DualRailNetlist.abs_sub_supplyCurrent_le_sum`: the data-dependent current, pair
  by pair.
* `Cslib.Digital.DualRailNetlist.abs_sub_supplyCurrent_le`: the data-dependent current, with the
  capacitances in a box.
* `Cslib.Digital.sum_abs_comp_sub_mul_le_of_support`: a pulse within one cycle does not overlap.

## References

* [K. Tiri, I. Verbauwhede, *A Logic Level Design Methodology for a Secure DPA Resistant ASIC or
  FPGA Implementation*, §4][TiriVerbauwhede2004]
-/

@[expose] public section

namespace Cslib.Digital

open Finset

/-- **The capacitive charge model** (declared): the charge drawn from the supply at voltage `V`
when the first `n` wires go from the values `before` to the values `after`, with load capacitance
`C w` on wire `w`: `C w * V` for every rising wire. -/
def switchingCharge {K : Type*} [CommRing K] [LinearOrder K] (C : ℕ → K) (V : K) (n : ℕ)
    (before after : List Bool) : K :=
  ∑ w ∈ risingWires n before after, C w * V

/-- **The pulse train**: the charges `Q k` of the cycles `k < K` of period `T`, each drawn with the
pulse shape `p`, as a current `∑ k < K, Q k * p (t - k T)` at time `t`. -/
def pulseTrain (Q : ℕ → ℝ) (p : ℝ → ℝ) (T : ℝ) (K : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ range K, Q k * p (t - k * T)

/-- A pulse train with a continuous pulse shape is continuous. -/
theorem continuous_pulseTrain (Q : ℕ → ℝ) {p : ℝ → ℝ} (hp : Continuous p) (T : ℝ) (K : ℕ) :
    Continuous (pulseTrain Q p T K) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (hp.comp (continuous_sub_right _))

/-- **The difference of two pulse trains.** If the charges of every cycle differ by at most `q`
and the overlap sum `∑ k < K, |p (t - k T)|` is at most `P`, the two currents differ by at most
`q * P` at time `t`. -/
theorem abs_pulseTrain_sub_le {K : ℕ} {Q₀ Q₁ : ℕ → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (hQ : ∀ k < K, |Q₀ k - Q₁ k| ≤ q) {p : ℝ → ℝ} {T t P : ℝ}
    (hP : ∑ k ∈ range K, |p (t - k * T)| ≤ P) :
    |pulseTrain Q₀ p T K t - pulseTrain Q₁ p T K t| ≤ q * P := by
  rw [pulseTrain, pulseTrain, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ range K, |Q₀ k * p (t - k * T) - Q₁ k * p (t - k * T)|
      ≤ ∑ k ∈ range K, q * |p (t - k * T)| := sum_le_sum fun k hk => by
        rw [← sub_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (hQ k (mem_range.1 hk)) (abs_nonneg _)
    _ ≤ q * P := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hP hq

/-- **A pulse within one cycle does not overlap.** If the pulse shape `p` vanishes outside
`[0, T)`, `T > 0`, and `|p| ≤ P`, then at every time at most one cycle's pulse is nonzero, so the
overlap sum `∑ k < K, |p (t - k T)|` is at most `P`. -/
theorem sum_abs_comp_sub_mul_le_of_support {p : ℝ → ℝ} {T P : ℝ} (hT : 0 < T)
    (hp : ∀ s, s < 0 ∨ T ≤ s → p s = 0) (hP : ∀ s, |p s| ≤ P) (K : ℕ) (t : ℝ) :
    ∑ k ∈ range K, |p (t - k * T)| ≤ P := by
  have hP0 : 0 ≤ P := (abs_nonneg _).trans (hP 0)
  -- only the cycle `⌊t / T⌋` can contribute
  have hone : ∀ k ∈ range K, |p (t - k * T)| ≠ 0 → k = ⌊t / T⌋₊ := by
    intro k _ hk
    by_contra hne
    have hin : 0 ≤ t - k * T ∧ t - k * T < T := by
      by_contra hin
      exact hk (by rw [hp _ (by simpa only [not_and_or, not_le, not_lt] using hin), abs_zero])
    refine hne (Nat.floor_eq_iff (div_nonneg ?_ hT.le) |>.2 ⟨?_, ?_⟩).symm
    · nlinarith [hin.1, Nat.cast_nonneg (α := ℝ) k]
    · rw [le_div_iff₀ hT]; linarith [hin.1]
    · rw [div_lt_iff₀ hT]; linarith [hin.2]
  rw [← sum_filter_of_ne hone]
  refine (sum_le_card_nsmul _ _ P fun k _ => hP _).trans ?_
  have hcard : (filter (fun k => k = ⌊t / T⌋₊) (range K)).card ≤ 1 :=
    card_le_one.2 fun a ha b hb => by
      rw [mem_filter] at ha hb
      rw [ha.2, hb.2]
  rw [nsmul_eq_mul]
  nlinarith [show ((filter (fun k => k = ⌊t / T⌋₊) (range K)).card : ℝ) ≤ 1 by
    exact_mod_cast hcard]

namespace Netlist

/-- **The supply current of a run** under the declared model: the run of the netlist `N` over the
inputs `us` from the state `x`, for `K` cycles of period `T`; in cycle `k` the wires that rise
from the precharge phase to the evaluation phase draw the charge `C w * V` each, with the pulse
shape `p`. -/
noncomputable def supplyCurrent (N : Netlist) (C : ℕ → ℝ) (V : ℝ) (p : ℝ → ℝ) (T : ℝ) (K : ℕ)
    (us : ℕ → BitString N.inputs) (x : BitString N.regs) : ℝ → ℝ :=
  pulseTrain (fun k => switchingCharge C V N.signalCount N.precharge
    (N.signals (us k) (N.run us x k))) p T K

end Netlist

namespace DualRailNetlist

variable {D : DualRailNetlist}

/-- **Every state of a run of a WDDL netlist is valid**, when the inputs of every cycle and the
first state are valid dual-rail values. -/
theorem stateValid_run (h : D.isWDDL = true) {us : ℕ → BitString D.netlist.inputs}
    (hu : ∀ k, D.InputsValid (us k)) {x : BitString D.netlist.regs} (hx : D.StateValid x) :
    ∀ k, D.StateValid (D.netlist.run us x k)
  | 0 => hx
  | k + 1 => stateValid_step h (hu k) (stateValid_run h hu hx k)

/-- **The data-dependent charge of a WDDL netlist, pair by pair**: between two valid dual-rail
data values, the charge drawn in the evaluation phase changes by at most `|C p.t - C p.f| * V`
summed over the pairs. -/
theorem abs_sub_switchingCharge_le_sum (h : D.isWDDL = true) {u u' : BitString D.netlist.inputs}
    {x x' : BitString D.netlist.regs} (hu : D.InputsValid u) (hx : D.StateValid x)
    (hu' : D.InputsValid u') (hx' : D.StateValid x') (C : ℕ → ℝ) {V : ℝ} (hV : 0 ≤ V) :
    |switchingCharge C V D.netlist.signalCount D.netlist.precharge (D.netlist.signals u x) -
        switchingCharge C V D.netlist.signalCount D.netlist.precharge
          (D.netlist.signals u' x')| ≤
      (D.pairs.map fun p => |C p.t - C p.f| * V).sum := by
  have hE (E : List Bool) : switchingCharge C V D.netlist.signalCount D.netlist.precharge E =
      switchingEnergy (fun w => C w * V) 1 D.netlist.signalCount D.netlist.precharge E := by
    simp [switchingCharge, switchingEnergy]
  rw [hE, hE]
  refine (abs_sub_switchingEnergy_le_sum h hu hx hu' hx' _ 1).trans_eq (congrArg List.sum ?_)
  refine List.map_congr_left fun p _ => ?_
  rw [one_pow, mul_one, ← sub_mul, abs_mul, abs_of_nonneg hV]

/-- **The data-dependent supply current of a WDDL netlist, pair by pair.** Two runs of a WDDL
netlist over `K` cycles, from valid dual-rail inputs and initial states, draw supply currents
(`Cslib.Digital.Netlist.supplyCurrent`) that differ at time `t` by at most
`(∑ pairs |C p.t - C p.f| * V) * P`, where `P` bounds the overlap sum
`∑ k < K, |p (t - k T)|` of the pulse shape. -/
theorem abs_sub_supplyCurrent_le_sum (h : D.isWDDL = true)
    {us us' : ℕ → BitString D.netlist.inputs} {x x' : BitString D.netlist.regs}
    (hu : ∀ k, D.InputsValid (us k)) (hx : D.StateValid x) (hu' : ∀ k, D.InputsValid (us' k))
    (hx' : D.StateValid x') (C : ℕ → ℝ) {V : ℝ} (hV : 0 ≤ V) {p : ℝ → ℝ} {T t P : ℝ} {K : ℕ}
    (hP : ∑ k ∈ range K, |p (t - k * T)| ≤ P) :
    |D.netlist.supplyCurrent C V p T K us x t - D.netlist.supplyCurrent C V p T K us' x' t| ≤
      (D.pairs.map fun p => |C p.t - C p.f| * V).sum * P :=
  abs_pulseTrain_sub_le (List.sum_nonneg fun _ hc => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hc
      positivity)
    (fun k _ => abs_sub_switchingCharge_le_sum h (hu k) (stateValid_run h hu hx k) (hu' k)
      (stateValid_run h hu' hx' k) C hV) hP

/-- **The data-dependent supply current of a WDDL netlist.** With every load capacitance in the
declared box `[Cmin, Cmax]`, two runs of a WDDL netlist from valid dual-rail inputs and initial
states draw supply currents that differ at time `t` by at most
`(number of pairs) * (Cmax - Cmin) * V * P`, where `P` bounds the overlap sum of the pulse
shape. -/
theorem abs_sub_supplyCurrent_le (h : D.isWDDL = true)
    {us us' : ℕ → BitString D.netlist.inputs} {x x' : BitString D.netlist.regs}
    (hu : ∀ k, D.InputsValid (us k)) (hx : D.StateValid x) (hu' : ∀ k, D.InputsValid (us' k))
    (hx' : D.StateValid x') {C : ℕ → ℝ} {Cmin Cmax : ℝ}
    (hC : ∀ w < D.netlist.signalCount, Cmin ≤ C w ∧ C w ≤ Cmax) {V : ℝ} (hV : 0 ≤ V)
    {p : ℝ → ℝ} {T t P : ℝ} {K : ℕ} (hP : ∑ k ∈ range K, |p (t - k * T)| ≤ P) :
    |D.netlist.supplyCurrent C V p T K us x t - D.netlist.supplyCurrent C V p T K us' x' t| ≤
      D.pairs.length * (Cmax - Cmin) * V * P := by
  have hP0 : 0 ≤ P := (sum_nonneg fun _ _ => abs_nonneg _).trans hP
  refine (abs_sub_supplyCurrent_le_sum h hu hx hu' hx' C hV hP).trans
    (mul_le_mul_of_nonneg_right ?_ hP0)
  have hle : ∀ p ∈ D.pairs, |C p.t - C p.f| * V ≤ (Cmax - Cmin) * V := by
    intro p hp
    obtain ⟨ht, hf⟩ := lt_signalCount h hp
    refine mul_le_mul_of_nonneg_right (abs_sub_le_iff.2 ⟨?_, ?_⟩) hV <;>
      linarith [hC _ ht, hC _ hf]
  calc (D.pairs.map fun p => |C p.t - C p.f| * V).sum
      ≤ (D.pairs.map fun _ => (Cmax - Cmin) * V).sum := List.sum_le_sum hle
    _ = D.pairs.length * (Cmax - Cmin) * V := by
      rw [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_assoc]

end DualRailNetlist

end Cslib.Digital
