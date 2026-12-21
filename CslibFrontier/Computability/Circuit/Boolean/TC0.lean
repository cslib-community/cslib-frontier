/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Majority
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.Parity
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.SimulationDepth

/-!
# TC⁰

**TC⁰** is the class of languages decided, at every input length, by circuits of polynomial size
and constant depth whose gates are negations, conjunctions and disjunctions of unbounded fan-in,
and majority gates of unbounded fan-in [Vollmer, Chapter 4][Vollmer1999]: the unbounded fan-in
basis extended by majority (`Unbounded.extInterpretation majority`). Every AC⁰ circuit is a TC⁰
circuit (`AC0_subset_TC0`), and majority is a single gate, so majority is in TC⁰
(`majority_mem_TC0`) but not in AC⁰: **AC⁰ is strictly contained in TC⁰** (`AC0_ssubset_TC0`).

TC⁰ is also the class of the threshold circuits of polynomial size and constant depth
(`TC0_eq_constDepth_threshold`) [Hajnal et al., Section 2][HMPST1993]. A majority gate is a
threshold gate (`Threshold.ofMajority`). Conversely, a threshold gate `Th^m_j` is a majority gate
on its `m` arguments padded with `m + 2` constants, `m + 1 - j` of them `true`, read from two
constant gates (`thresholdCircuitOfMajority`): three gates in depth two, whatever the fan-in. So
parity, which has threshold circuits of depth three and linear size
(`Threshold.parity_mem_constDepth`), is in TC⁰ (`parity_mem_TC0`).

## Main definitions

* `Cslib.Circuits.Boolean.TC0`: the class TC⁰.
* `Cslib.Circuits.Boolean.Threshold.majorityCircuit`: a gate of the threshold basis as a circuit
  with a majority gate.
* `Cslib.Circuits.Boolean.majorityCost`: majority-gate depth cost over `Unbounded.extSignature`
  (negations and nullary constants free).

## Main results

* `Cslib.Circuits.Boolean.AC0_ssubset_TC0`: `AC⁰ ⊊ TC⁰`.
* `Cslib.Circuits.Boolean.TC0_eq_constDepth_threshold`: TC⁰ is the class of threshold circuits of
  polynomial size and constant depth.
* `Cslib.Circuits.Boolean.Threshold.depthWith_majorityCircuit_le`,
  `Cslib.Circuits.Boolean.Threshold.totalFanIn_majorityCircuit_le`,
  `Cslib.Circuits.Boolean.exists_majorityCircuit_of_thresholdCircuit`: majority-depth, total
  fan-in, and simulation bounds for lowering unweighted threshold circuits to majority circuits.
* `Cslib.Circuits.Boolean.parity_mem_TC0`: parity is in TC⁰.

## References

* [H. Vollmer, *Introduction to Circuit Complexity*][Vollmer1999]
* [A. Hajnal, W. Maass, P. Pudlák, M. Szegedy, G. Turán, *Threshold circuits of bounded
  depth*][HMPST1993]
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

/-- **TC⁰**: the languages over `Bool` decided, at every input length, by circuits with majority
gates of polynomially bounded size and constant depth. -/
def TC0 : Set (Language Bool) :=
  ConstDepth (Unbounded.extInterpretation majority)

/-- **AC⁰ ⊆ TC⁰**: every AC⁰ circuit is a circuit with majority gates. -/
theorem AC0_subset_TC0 : AC0 ⊆ TC0 :=
  ConstDepth.mono Unbounded.toExt

/-- **Majority is in TC⁰**: it is a single gate. -/
theorem majority_mem_TC0 : Language.ofSlices majority ∈ TC0 := by
  refine ConstDepth.mem_iff.2 ⟨1, fun _ => 1, by fun_prop, fun n =>
    ⟨Circuit.oneGate (σ := Unbounded.extSignature) (.gate n) id, fun x => ?_,
      (Circuit.depth_oneGate _ _).le, le_rfl⟩⟩
  funext j
  rw [Language.slice_ofSlices]
  rfl

/-- **AC⁰ is strictly contained in TC⁰.** -/
theorem AC0_ssubset_TC0 : AC0 ⊂ TC0 :=
  Set.ssubset_iff_of_subset AC0_subset_TC0 |>.2 ⟨_, majority_mem_TC0, majority_notMem_AC0⟩

/-- Majority-gate depth cost over `Unbounded.extSignature`: negations and nullary constants
(`true = .ac (.and 0)`, `false = .ac (.or 0)`) are free (`0`), while majority gates and
non-nullary conjunctions/disjunctions cost `1`. -/
def majorityCost : Unbounded.ExtOp → ℕ
  | .ac .not => 0
  | .ac (.and 0) => 0
  | .ac (.or 0) => 0
  | .ac (.and (_ + 1)) => 1
  | .ac (.or (_ + 1)) => 1
  | .gate _ => 1

private theorem depthWith_constCircuit_zero (m : ℕ) (b : Bool) :
    (Unbounded.constCircuit (n := m) Unbounded.toExt b).depthWith majorityCost ≤ 0 := by
  cases b <;>
  · unfold Unbounded.constCircuit
    refine (Circuit.depthWith_le_mul_depth (b := 0) _ fun k => ?_).trans_eq (Nat.zero_mul _)
    have hk0 : k.val = 0 := by have := k.isLt; change k.val < 1 at this; omega
    rcases k with ⟨_, _⟩; subst hk0; rfl

namespace Threshold

/-- A gate of the threshold basis as a circuit over the basis of TC⁰: a negation is a negation, and
the threshold gate `Th^m_j` is a majority gate of `2 m + 2` arguments, its `m` arguments padded with
`m + 1 - j` copies of `true` and the rest copies of `false`. -/
def majorityCircuit : (op : Op) → Circuit Unbounded.extSignature (signature.Arity op) 1
  | .not => Circuit.oneGate (σ := Unbounded.extSignature) (.ac .not) id
  | .threshold m j => thresholdCircuitOfMajority Unbounded.toExt
      (Circuit.oneGate (σ := Unbounded.extSignature) (.gate (m + (m + 2))) id) (min j (m + 1))

/-- The circuit of a gate computes the gate. -/
theorem computes_majorityCircuit (op : Op) :
    (majorityCircuit op).Computes (Unbounded.extInterpretation majority)
      (single (interpretation op)) := by
  intro x
  funext o
  rw [Subsingleton.elim o 0]
  cases op with
  | not => rfl
  | threshold m j =>
    rw [majorityCircuit, eval_thresholdCircuitOfMajority (fun y => funext fun _ => rfl)
      (min_le_right _ _)]
    simp only [single_apply, interpretation_threshold]
    rcases le_total j (m + 1) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, threshold_eq_false_of_lt (show m < m + 1 by omega),
        threshold_eq_false_of_lt (show m < j by omega)]

/-- The circuit of a gate has at most three gates. -/
theorem size_majorityCircuit_le (op : Op) : (majorityCircuit op).size ≤ 3 := by
  cases op with
  | not => simp [majorityCircuit]
  | threshold m j => simp [majorityCircuit, size_thresholdCircuitOfMajority]

/-- The circuit of a gate has depth at most two. -/
theorem depth_majorityCircuit_le (op : Op) : (majorityCircuit op).depth ≤ 2 := by
  cases op with
  | not => simp [majorityCircuit]
  | threshold m j =>
    exact (depth_thresholdCircuitOfMajority_le _).trans (by simp)

/-- Lowering an unweighted `Threshold.Op` via `Threshold.majorityCircuit` preserves
`majorityCost`-depth `≤ Threshold.thresholdCost`. -/
theorem depthWith_majorityCircuit_le (op : Op) :
    (majorityCircuit op).depthWith majorityCost ≤ thresholdCost op := by
  cases op with
  | not =>
    simp only [majorityCircuit, Circuit.depthWith_oneGate, majorityCost, thresholdCost_not, le_refl]
  | threshold m j =>
    have htrue := depthWith_constCircuit_zero m true
    have hfalse := depthWith_constCircuit_zero m false
    circuit_bound [majorityCircuit, thresholdCircuitOfMajority, padCircuit, Circuit.id,
      majorityCost, thresholdCost_threshold]

/-- `Threshold.majorityCircuit op` uses at most `2 * op.arity + 2` wires. -/
theorem totalFanIn_majorityCircuit_le (op : Op) :
    (majorityCircuit op).totalFanIn ≤ 2 * op.arity + 2 := by
  have hconst (m : ℕ) (b : Bool) :
      (Unbounded.constCircuit (n := m) Unbounded.toExt b).totalFanIn = 0 := by
    cases b <;>
      rw [Unbounded.constCircuit, Circuit.totalFanIn_mapOp, Circuit.totalFanIn,
        Circuit.cost_program_oneGate]
  cases op with
  | not =>
    change (Circuit.oneGate (σ := Unbounded.extSignature) (.ac .not) id).totalFanIn ≤ 4
    rw [Circuit.totalFanIn, Circuit.cost_program_oneGate]
    decide
  | threshold m j =>
    dsimp only [majorityCircuit, thresholdCircuitOfMajority, padCircuit, Circuit.totalFanIn]
    rw [Circuit.cost_program_comp, Circuit.cost_program_append, Circuit.cost_program_comp,
      Circuit.cost_program_append, Circuit.cost_program_wiring, Circuit.cost_program_oneGate]
    change 0 + ((Unbounded.constCircuit (n := m) Unbounded.toExt true).totalFanIn +
      (Unbounded.constCircuit (n := m) Unbounded.toExt false).totalFanIn + 0) + (m + (m + 2)) ≤
      2 * m + 2
    rw [hconst, hconst]
    omega

end Threshold

/-- Lowering an unweighted `Circuit Threshold.signature n m` to an equivalent
`Circuit Unbounded.extSignature n m` over `Unbounded.extInterpretation majority` via
`Threshold.majorityCircuit`, preserving evaluation and bounding majority-gate depth, raw depth,
gate count, and total wire count (`Circuit.totalFanIn`). -/
theorem exists_majorityCircuit_of_thresholdCircuit {n m : ℕ}
    (T : Circuit Threshold.signature n m) :
    ∃ D : Circuit Unbounded.extSignature n m,
      D.eval (Unbounded.extInterpretation majority) = T.eval Threshold.interpretation ∧
      D.depthWith majorityCost ≤ T.depthWith Threshold.thresholdCost ∧
      D.depth ≤ 2 * T.depth ∧
      D.size ≤ 3 * T.size ∧
      D.totalFanIn ≤ 2 * T.totalFanIn + 2 * T.size := by
  let D : Circuit Unbounded.extSignature n m := T.simulate Threshold.majorityCircuit
  refine ⟨D, ?_, ?_, ?_, ?_, ?_⟩
  · exact T.eval_simulate Threshold.majorityCircuit Threshold.computes_majorityCircuit
  · exact (Circuit.depthWith_simulate_le majorityCost T Threshold.majorityCircuit).trans
      (T.depthWith_mono Threshold.depthWith_majorityCircuit_le)
  · exact (T.depth_simulate_le Threshold.majorityCircuit).trans
      (T.depthWith_le_mul_depth fun _ => Threshold.depth_majorityCircuit_le _)
  · exact (T.size_simulate Threshold.majorityCircuit).trans_le
      ((T.program.cost_mono Threshold.size_majorityCircuit_le).trans_eq (T.program.cost_const 3))
  · calc D.totalFanIn = T.program.cost (fun op => (Threshold.majorityCircuit op).totalFanIn) :=
          T.totalFanIn_simulate Threshold.majorityCircuit
      _ ≤ T.program.cost (fun op => 2 * Threshold.signature.Arity op + 2) :=
          T.program.cost_mono Threshold.totalFanIn_majorityCircuit_le
      _ = 2 * T.totalFanIn + 2 * T.size := by
          unfold Circuit.totalFanIn
          rw [Program.cost_eq_sum, Program.cost_eq_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm 2]

/-- **TC⁰ is the class of threshold circuits of polynomial size and constant depth**: majority
gates are threshold gates, and a threshold gate is a majority gate with constants. -/
theorem TC0_eq_constDepth_threshold : TC0 = ConstDepth Threshold.interpretation :=
  (ConstDepth.mono Threshold.ofMajority).antisymm (ConstDepth.subset_of_simulation fun op =>
    ⟨_, Threshold.computes_majorityCircuit op, Threshold.size_majorityCircuit_le op,
      Threshold.depth_majorityCircuit_le op⟩)

/-- **Parity is in TC⁰**: it has threshold circuits of depth three and linear size. -/
theorem parity_mem_TC0 : Language.ofSlices parity ∈ TC0 :=
  TC0_eq_constDepth_threshold ▸ Threshold.parity_mem_constDepth

end Cslib.Circuits.Boolean
