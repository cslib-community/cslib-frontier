/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for `RealWPluck.Defs`

Concrete checks for `IsSpread`, `IsUnspread`, `WeightedFamily.eval`, `WeightedFamily.IsPruned`,
`interBoundA`, `MonotoneRealCircuit`, `TriangleDAG`, `minMonotoneRealCircuitSize_le`, and
`minTriangleDAGSize_le`.
-/

public section

namespace CslibFrontierTests.RealWPluckDefs

open Cslib.Circuits.Monotone.RealWPluck

/-- `{{0}, {1}}` on `Fin 2` is `2`-spread of width `1`, and `{∅, {0}}` on `Fin 1` is `2`-unspread
of width `1`. -/
example : IsSpread 2 1 ({{0}, {1}} : Finset (Finset (Fin 2))) ∧
    IsUnspread 2 1 ({∅, {0}} : Finset (Finset (Fin 1))) := by
  refine ⟨⟨⟨{0}, by simp⟩, fun A hA => ?_, fun S => ?_⟩, ⟨fun T hT => ?_, fun K s hKs hs => ?_⟩⟩
  · rcases Finset.mem_insert.mp hA with rfl | hA <;> simp_all
  · by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · have hS : S = {0, 1} := by ext i; fin_cases i <;> simp [h0, h1]
      subst hS; norm_num [Finset.filter_insert, Finset.filter_singleton, Finset.subset_iff]
    · have hS : S = {0} := by ext i; fin_cases i <;> simp [h0, h1]
      subst hS; norm_num [Finset.filter_insert, Finset.filter_singleton, Finset.subset_iff]
    · have hS : S = {1} := by ext i; fin_cases i <;> simp [h0, h1]
      subst hS; norm_num [Finset.filter_insert, Finset.filter_singleton, Finset.subset_iff]
    · have hS : S = ∅ := by ext i; fin_cases i <;> simp [h0, h1]
      subst hS; norm_num [Finset.filter_insert, Finset.filter_singleton, Finset.subset_iff]
  · rcases Finset.mem_insert.mp hT with rfl | hT <;> simp_all
  · have hs1 : s = 1 := by omega
    subst hs1
    have hK0 : K = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hK0
    norm_num [Finset.filter_insert, Finset.filter_singleton]

/-- A pruned weighted family on `{∅, {0}}` evaluates to `0` on `∅` and `1` on `{0, 1}`. -/
example :
    let F : WeightedFamily (Fin 2) :=
      { dom := {∅, {0}}, empty_mem := by simp, weight := fun T => if T = ∅ then 0 else 1 }
    F.IsPruned ∧ F.eval ∅ = 0 ∧ F.eval {0, 1} = 1 := by
  intro F
  refine ⟨fun K hK T hT hKT => ?_, ?_, ?_⟩
  · rcases Finset.mem_insert.mp hK with rfl | hK <;>
      rcases Finset.mem_insert.mp hT with rfl | hT <;> simp_all [F]
  · simp [F, WeightedFamily.eval, Finset.filter_insert, Finset.filter_singleton]
  · simp [F, WeightedFamily.eval, Finset.filter_insert, Finset.filter_singleton]

/-- Concrete values of `interBoundA`: `A_1(1, 1) = 1` and `A_2(1, 1) = 3`. -/
example : interBoundA 1 1 1 = 1 ∧ interBoundA 1 2 1 = 3 := by
  decide

/-- An input wire `x₀` forms a size-`0` monotone real circuit and size-`0` Triangle-DAG separating
`{{0}}` from `{∅}`, witnessing `minMonotoneRealCircuitSize = 0` and `minTriangleDAGSize = 0`. -/
example :
    let C : MonotoneRealCircuit 2 1 0 :=
      { gateFn := Fin.elim0, gateMono := fun g => Fin.elim0 g, gateIn := fun g => Fin.elim0 g,
        out := Wire.input 0 }
    ComputesBoolFn C (fun x : Finset (Fin 1) => (0 : Fin 1) ∈ x) ∧
      minMonotoneRealCircuitSize ({{0}} : Finset (Finset (Fin 1))) {∅} = 0 ∧
      minTriangleDAGSize ({{0}} : Finset (Finset (Fin 1))) {∅} = 0 := by
  intro C
  have T : TriangleDAG 1 0 {{0}} {∅} :=
    { left := fun g => Fin.elim0 g, right := fun g => Fin.elim0 g,
      upper := Fin.elim0, lower := Fin.elim0, out := Sum.inl 0,
      cover_step := fun g => Fin.elim0 g, cover_root := fun x hx y hy => by simp_all }
  refine ⟨fun x => ?_, Nat.eq_zero_of_le_zero (minMonotoneRealCircuitSize_le C ?_),
    Nat.eq_zero_of_le_zero (minTriangleDAGSize_le T)⟩
  · by_cases h : (0 : Fin 1) ∈ x <;>
      simp [C, MonotoneRealCircuit.eval, MonotoneRealCircuit.evalWire, h]
  · intro x hx y hy
    simp_all [C, MonotoneRealCircuit.eval, MonotoneRealCircuit.evalWire]

end CslibFrontierTests.RealWPluckDefs
