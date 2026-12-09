/-
Copyright (c) 2026 Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Comparator.BasicAndFusion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Client tests for `Circuit.Comparator.BasicAndFusion`

Strict-module client checks exercising:
1. Explicit comparator-circuit evaluation, active-wire cone pruning, and dead-wire compaction
   (`ComparatorCircuit.active_bounds_and_compact`) on a 4-wire `OR_2` circuit with two dead wires;
2. Concrete Hamming conservation, `COPY` fan-out-`2` impossibility, `(1, 0)`-deficit drop, and
   backward KW routing (`conservation_fanout_and_kwRouting`);
3. Semifilter `pairCoverComplexity` (`ComparatorCircuit.pairCoverComplexity_le_size`), universal
   submodular wire fusion (`ComparatorCircuit.submodular_le_sum_activeCounts`), and all-field
   witness-matrix rank bounds (`ComparatorCircuit.rank_le_sum_active_witnessSlices`) over `ℚ`;
4. De Morgan and monotone formula compilers and class inclusions
   (`formula_compilers_and_class_inclusions`);
5. Concrete `parity 4` (`12` gates vs `16` formula leaves), `threshold 8 2` (`13` gates vs
   `24` formula leaves), and `majority 32` (`d = 5`: `240` gates vs `272` formula leaves) instances
   of `parity_threshold_majority_comparator_separations`;
6. Cyclic `S³`-Lyapunov compilation of a 3-vertex directed switching network with a back-edge and
   membership `dirStConnBitsLang ∈ ComparatorP`
   (`exists_comparatorCircuit_of_dirSwitchingNetwork_and_MonotoneNL_subset`);
7. `#guard_msgs` `#print axioms` checks across all 29 public declarations.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Comparator.BasicAndFusion

open Cslib Cslib.Circuits Cslib.Circuits.Comparator

/-! ### 1. Dead-wire compaction and active-wire multiplicity witnesses -/

/-- A 4-wire monotone comparator circuit computing `x 0 || x 1` at wire `1`, with dead wires `2, 3`
and one inactive gate `(2, 3)`. -/
private abbrev or2WithDeadWires : ComparatorCircuit 2 where
  wires := 4
  init := fun
    | 0 => .pos 0
    | 1 => .pos 1
    | 2 => .pos 0
    | 3 => .const true
  gates := [⟨0, 1, by decide⟩, ⟨2, 3, by decide⟩]
  out := 1

/-- Binder-free witness for `ComparatorCircuit.active_bounds_and_compact`: `or2WithDeadWires` has
`inputWireCount = 3` and `wires = 4`, yet only `2` active literal wires, and compacts to `≤ 3`
wires with `≤ 2` input wires. -/
example :
    or2WithDeadWires.IsMonotone ∧
    Monotone or2WithDeadWires.eval ∧
    or2WithDeadWires.eval (fun i => decide (i = 0)) = true ∧
    or2WithDeadWires.eval (fun _ => false) = false ∧
    or2WithDeadWires.inputWireCount = 3 ∧
    or2WithDeadWires.activeInputWireCount = 2 ∧
    ∃ C' : ComparatorCircuit 2,
      (∀ x, C'.eval x = or2WithDeadWires.eval x) ∧ C'.IsMonotone ∧
      C'.wires ≤ 3 ∧ C'.size ≤ 2 ∧ C'.inputWireCount ≤ 2 := by
  have hm : or2WithDeadWires.IsMonotone := fun w => by fin_cases w <;> rfl
  obtain ⟨hmono, -, -, -, C', heval, hm', hw', hsz', hin'⟩ :=
    or2WithDeadWires.active_bounds_and_compact
  have hin3 : or2WithDeadWires.inputWireCount = 3 := by decide
  have hact_set : or2WithDeadWires.activeWires = ({0, 1} : Finset (Fin 4)) := by decide
  have hpos0 : or2WithDeadWires.activePosCount 0 = 1 := by
    rw [ComparatorCircuit.activePosCount, hact_set]
    have hs : ({w ∈ ({0, 1} : Finset (Fin 4)) | or2WithDeadWires.init w = .pos 0}) = {0} := by
      ext w; fin_cases w <;> simp
    rw [hs, Finset.card_singleton]
  have hpos1 : or2WithDeadWires.activePosCount 1 = 1 := by
    rw [ComparatorCircuit.activePosCount, hact_set]
    have hs : ({w ∈ ({0, 1} : Finset (Fin 4)) | or2WithDeadWires.init w = .pos 1}) = {1} := by
      ext w; fin_cases w <;> simp
    rw [hs, Finset.card_singleton]
  have hneg : ∀ i, or2WithDeadWires.activeNegCount i = 0 := fun i => by
    rw [ComparatorCircuit.activeNegCount, hact_set, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro w _; fin_cases w <;> simp
  have hact2 : or2WithDeadWires.activeInputWireCount = 2 := by
    rw [ComparatorCircuit.activeInputWireCount, Fin.sum_univ_two, hpos0, hpos1, hneg, hneg]
  have hsz2 : or2WithDeadWires.size = 2 := rfl
  refine ⟨hm, hmono hm, by decide, by decide, hin3, hact2, C', heval, hm' hm, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega

/-! ### 2. Conservation, anti-monotone `(1, 0)`-deficit drop, and `COPY` impossibility -/

/-- Concrete witness for `conservation_fanout_and_kwRouting`, including a strict `anti = true`
deficit drop and a local KW backward wire router on a 3-wire state fixing wire `2`. -/
example :
    ((∑ w, (or2WithDeadWires.evalState (fun i => decide (i = 0)) w).toNat) = 3) ∧
    (¬ ∀ x : BitString 1,
      evalGates ([⟨0, 1, by decide⟩] : List (ComparatorGate 2))
        (fun w => ((if w = 0 then WireInit.pos 0 else .const false) : WireInit 1).eval x) 0 = x 0 ∧
      evalGates ([⟨0, 1, by decide⟩] : List (ComparatorGate 2))
        (fun w => ((if w = 0 then WireInit.pos 0 else .const false) : WireInit 1).eval x) 1 = x 0) ∧
    (let g : ComparatorGate 3 := ⟨0, 1, by decide⟩
     let s₁ : Fin 3 → Bool := fun i => decide (i = 0 ∨ i = 2)
     let s₂ : Fin 3 → Bool := fun i => decide (i = 1)
     let diff (a b : Fin 3 → Bool) := Finset.univ.filter fun w => a w = true ∧ b w = false
     (diff (g.apply s₁) (g.apply s₂)).card + 1 = (diff s₁ s₂).card ∧
     ∃ ι : ↥(diff (g.apply s₁) (g.apply s₂)) → ↥(diff s₁ s₂),
       Function.Injective ι ∧
       ∀ u, (u.val ≠ g.first ∧ u.val ≠ g.second → (ι u).val = u.val) ∧
         ((u.val = g.first ∨ u.val = g.second) →
           (ι u).val = g.first ∨ (ι u).val = g.second)) := by
  obtain ⟨hcons, hnocopy, hkw⟩ := conservation_fanout_and_kwRouting
  refine ⟨?_, ?_, ?_⟩
  · rw [hcons]
    decide
  · refine hnocopy (fun w => if w = 0 then .pos 0 else .const false)
      (fun w => by fin_cases w <;> rfl)
      (by simp [Finset.card_filter])
      [⟨0, 1, by decide⟩] 0 1 (by decide)
  · intro g s₁ s₂ diff
    have hspec := hkw g s₁ s₂
    simpa [g, s₁, s₂, diff] using hspec

/-! ### 3. Semifilter `pairCoverComplexity`, submodular fusion, and witness-matrix rank -/

/-- Binder-free witness for `pairCoverComplexity_le_size`, `submodular_le_sum_activeCounts`, and
`rank_le_sum_active_witnessSlices` over `ℚ` on `or2WithDeadWires`. -/
example :
    Fusion.pairCoverComplexity {x : BitString 2 | or2WithDeadWires.eval x = true}
      (fun i => {x | x i = true}) ≤ 2 ∧
    ((let μ : (Bool → Bool) → ℕ := fun g => if g false = g true then 0 else 1
      μ (fun b => or2WithDeadWires.eval (fun _ => b)) ≤
        ∑ i : Fin 2, (or2WithDeadWires.activePosCount i * μ (fun b => b) +
          or2WithDeadWires.activeNegCount i * μ (fun b => !b)))) ∧
    (let x : Fin 2 → Finset (Fin 2) := fun i => {i}
     let y : Unit → Finset (Fin 2) := fun _ => ∅
     let A : Matrix (Fin 2) Unit ℚ := Matrix.of fun _ _ => 1
     A.rank ≤ ∑ i : Fin 2,
       or2WithDeadWires.activePosCount i * (MonotoneSpanProgram.posWitnessSlice x y A i).rank) := by
  have hm : or2WithDeadWires.IsMonotone := fun w => by fin_cases w <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · exact or2WithDeadWires.pairCoverComplexity_le_size hm
  · intro μ
    refine or2WithDeadWires.submodular_le_sum_activeCounts μ rfl rfl (fun f h => ?_)
      (fun b _ => b)
    dsimp only [μ]
    have h4 : ∀ a b c d : Bool,
        (if (a && c) = (b && d) then 0 else 1) + (if (a || c) = (b || d) then 0 else 1) ≤
          (if a = b then 0 else 1) + (if c = d then 0 else 1) := by decide
    exact h4 (f false) (f true) (h false) (h true)
  · intro x y A
    have hx : ∀ u : Fin 2, or2WithDeadWires.eval (fun i => decide (i ∈ x u)) = true := by decide
    have hy : ∀ v : Unit, or2WithDeadWires.eval (fun i => decide (i ∈ y v)) = false := by decide
    exact (or2WithDeadWires.rank_le_sum_active_witnessSlices x y hx hy A).2 hm

/-! ### 4. Formula compilers, class inclusions, and concrete separations -/

private abbrev sampleBoolFormula : Formula Boolean.signature 2 :=
  Formula.gate Boolean.Op.or (fun j =>
    if j = 0 then .input 0 else Formula.gate Boolean.Op.not (fun _ => .input 1))

private abbrev sampleMonFormula : Formula Monotone.signature 2 :=
  Formula.gate Monotone.Op.and (fun j => if j = 0 then .input 0 else .input 1)

/-- Concrete check of `formula_compilers_and_class_inclusions` (both formula compilers and all five
class inclusions) and concrete separating `n = 4, 8, 32` instances of
`parity_threshold_majority_comparator_separations`. -/
example :
    (∃ C : ComparatorCircuit 2,
      C.Computes (sampleBoolFormula.eval Boolean.interpretation) ∧
      C.inputWireCount = 2 ∧ C.size = 1 ∧ C.wires ≤ 3) ∧
    (∃ C : ComparatorCircuit 2,
      C.IsMonotone ∧
      C.Computes (sampleMonFormula.eval Monotone.interpretation) ∧
      C.inputWireCount = 2 ∧ C.size ≤ 1 ∧ C.wires ≤ 2) ∧
    Boolean.NC 1 ⊆ ComparatorP ∧
    Monotone.MonotoneNC 1 ⊆ MonotoneCC ∧
    MonotoneCC ⊆ ComparatorP ∧
    MonotoneCC ⊆ Monotone.MonotonePPoly ∧
    ComparatorP ⊆ Boolean.PPoly ∧
    (∃ C : ComparatorCircuit 4,
      C.Computes (Cslib.parity 4) ∧ C.wires = 8 ∧ C.size = 12) ∧
    (∀ F : Formula Boolean.signature 4,
      F.Computes Boolean.interpretation (Cslib.parity 4) → 16 ≤ F.leafSize) ∧
    (∃ C : ComparatorCircuit 8,
      C.IsMonotone ∧ C.Computes (Cslib.threshold 8 2) ∧ C.wires = 8 ∧ C.size = 13) ∧
    (∀ F : Formula Monotone.signature 8,
      F.Computes Monotone.interpretation (Cslib.threshold 8 2) → 24 ≤ F.leafSize) ∧
    (∃ C : ComparatorCircuit 32,
      C.IsMonotone ∧ C.Computes (Cslib.majority 32) ∧ C.wires = 32 ∧ C.size = 240) ∧
    (∀ F : Formula Boolean.signature 32,
      F.Computes Boolean.interpretation (Cslib.majority 32) → 272 ≤ F.leafSize) := by
  obtain ⟨hbcomp, hmcomp, hnc, hmnc, hmcc_cc, hmcc_mp, hcc_p⟩ :=
    formula_compilers_and_class_inclusions
  obtain ⟨hpar, hth2, hmaj⟩ := parity_threshold_majority_comparator_separations
  obtain ⟨⟨Cp, hCp⟩, hpar_lb⟩ := hpar 4 (by omega)
  obtain ⟨⟨Ct, hCt⟩, hth2_lb⟩ := hth2 8 (by omega)
  obtain ⟨⟨Cm, hCm⟩, hmaj_lb⟩ := hmaj 5
  obtain ⟨Cb, hCb_c, hCb_in, hCb_sz, hCb_w⟩ := hbcomp sampleBoolFormula
  obtain ⟨Cmon, hCmon_m, hCmon_c, hCmon_in, hCmon_sz, hCmon_w⟩ := hmcomp sampleMonFormula
  have hth2_24 : ∀ F : Formula Monotone.signature 8,
      F.Computes Monotone.interpretation (Cslib.threshold 8 2) → 24 ≤ F.leafSize := by
    intro F hF
    have hlb := hth2_lb F hF
    have hlog8 : Real.logb 2 (8 : ℝ) = 3 := by
      have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [h8, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      norm_num
    rw [Nat.cast_ofNat, hlog8] at hlb
    norm_num at hlb
    exact hlb
  refine ⟨⟨Cb, hCb_c, ?_, ?_, ?_⟩, ⟨Cmon, hCmon_m, hCmon_c, ?_, ?_, ?_⟩,
    hnc, hmnc, hmcc_cc, hmcc_mp, hcc_p, ⟨Cp, hCp⟩, hpar_lb, ⟨Ct, hCt⟩, hth2_24,
    ⟨Cm, hCm⟩, hmaj_lb⟩
  · simpa [sampleBoolFormula, Formula.leafSize_gate, Fin.sum_univ_two, Fin.sum_univ_one]
      using hCb_in
  · simpa [sampleBoolFormula, Formula.cost_gate, Fin.sum_univ_two, Fin.sum_univ_one] using hCb_sz
  · simpa [sampleBoolFormula, Formula.size_gate, Fin.sum_univ_two, Fin.sum_univ_one] using hCb_w
  · simpa [sampleMonFormula, Formula.leafSize_gate, Fin.sum_univ_two] using hCmon_in
  · simpa [sampleMonFormula, Formula.size_gate, Fin.sum_univ_two] using hCmon_sz
  · simpa [sampleMonFormula, Formula.size_gate, Fin.sum_univ_two] using hCmon_w

/-! ### 5. Cyclic directed switching network compilation and `dirStConnBitsLang ∈ ComparatorP` -/

/-- A 3-vertex cyclic directed monotone switching network (`0 → 1` on `x 0`, back-edge `1 → 0`
free, `1 → 2` on `x 1`) compiled to a comparator circuit. -/
private def cyclicNet3 : Monotone.MonotoneSwitchingNetwork 2 where
  size := 3
  start := 0
  target := 2
  edges := [⟨0, 1, some 0⟩, ⟨1, 0, none⟩, ⟨1, 2, some 1⟩]

example :
    (∃ C : ComparatorCircuit 2,
      C.Computes cyclicNet3.evalDir ∧
      C.eval (fun _ => true) = true ∧
      C.eval (fun i => decide (i = 0)) = false ∧
      C.size ≤ 27 * (1 + 3 + 4 * 27 * 3)) ∧
    Monotone.MonotoneNL ⊆ ComparatorP ∧
    Monotone.dirStConnBitsLang ∈ ComparatorP := by
  obtain ⟨hcomp, hsub, hconn⟩ :=
    exists_comparatorCircuit_of_dirSwitchingNetwork_and_MonotoneNL_subset
  obtain ⟨C, hC, hsz, -⟩ := hcomp cyclicNet3
  refine ⟨⟨C, hC, ?_, ?_, hsz⟩, hsub, hconn⟩
  · rw [hC]; decide
  · rw [hC]; decide

/-! ### 6. Axiom hygiene checks across all 29 public declarations -/

/-- info: 'Cslib.Circuits.Comparator.WireInit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms WireInit

/-- info: 'Cslib.Circuits.Comparator.WireInit.eval' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms WireInit.eval

/-- info: 'Cslib.Circuits.Comparator.WireInit.isMonotone' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms WireInit.isMonotone

/-- info: 'Cslib.Circuits.Comparator.WireInit.isInput' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms WireInit.isInput

/-- info: 'Cslib.Circuits.Comparator.ComparatorGate' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ComparatorGate

/-- info: 'Cslib.Circuits.Comparator.ComparatorGate.apply' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ComparatorGate.apply

/-- info: 'Cslib.Circuits.Comparator.evalGates' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms evalGates

/-- info: 'Cslib.Circuits.Comparator.ComparatorCircuit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ComparatorCircuit

/-- info: 'Cslib.Circuits.Comparator.ComparatorCircuit.size' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ComparatorCircuit.size

/-- info: 'Cslib.Circuits.Comparator.ComparatorCircuit.IsMonotone' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ComparatorCircuit.IsMonotone

/-- info: 'Cslib.Circuits.Comparator.ComparatorCircuit.evalState' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ComparatorCircuit.evalState

/-- info: 'Cslib.Circuits.Comparator.ComparatorCircuit.eval' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ComparatorCircuit.eval

/-- info: 'Cslib.Circuits.Comparator.ComparatorCircuit.Computes' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ComparatorCircuit.Computes

/--
info: 'Cslib.Circuits.Comparator.ComparatorCircuit.inputWireCount'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ComparatorCircuit.inputWireCount

/--
info: 'Cslib.Circuits.Comparator.ComparatorCircuit.activeWiresAux'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ComparatorCircuit.activeWiresAux

/--
info: 'Cslib.Circuits.Comparator.ComparatorCircuit.activeWires'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ComparatorCircuit.activeWires

/--
info: 'Cslib.Circuits.Comparator.ComparatorCircuit.activePosCount'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ComparatorCircuit.activePosCount

/--
info: 'Cslib.Circuits.Comparator.ComparatorCircuit.activeNegCount'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ComparatorCircuit.activeNegCount

/--
info: 'Cslib.Circuits.Comparator.ComparatorCircuit.activeInputWireCount'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ComparatorCircuit.activeInputWireCount

/--
info: 'Cslib.Circuits.Comparator.ComparatorCircuit.active_bounds_and_compact'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ComparatorCircuit.active_bounds_and_compact

/--
info: 'Cslib.Circuits.Comparator.ComparatorP'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ComparatorP

/--
info: 'Cslib.Circuits.Comparator.MonotoneCC'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MonotoneCC

/-- info: 'Cslib.Circuits.Comparator.conservation_fanout_and_kwRouting'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms conservation_fanout_and_kwRouting

/-- info: 'Cslib.Circuits.Comparator.ComparatorCircuit.pairCoverComplexity_le_size'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComparatorCircuit.pairCoverComplexity_le_size

/-- info: 'Cslib.Circuits.Comparator.ComparatorCircuit.submodular_le_sum_activeCounts'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComparatorCircuit.submodular_le_sum_activeCounts

/-- info: 'Cslib.Circuits.Comparator.ComparatorCircuit.rank_le_sum_active_witnessSlices'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComparatorCircuit.rank_le_sum_active_witnessSlices

/-- info: 'Cslib.Circuits.Comparator.formula_compilers_and_class_inclusions'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms formula_compilers_and_class_inclusions

/-- info: 'Cslib.Circuits.Comparator.parity_threshold_majority_comparator_separations'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parity_threshold_majority_comparator_separations

/--
info:
'Cslib.Circuits.Comparator.exists_comparatorCircuit_of_dirSwitchingNetwork_and_MonotoneNL_subset'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_comparatorCircuit_of_dirSwitchingNetwork_and_MonotoneNL_subset

end CslibFrontierTests.Computability.Circuit.Comparator.BasicAndFusion
