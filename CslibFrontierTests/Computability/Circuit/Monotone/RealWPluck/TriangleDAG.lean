/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.TriangleDAG
import Mathlib.Tactic.NormNum

/-!
# Tests for `RealWPluck.TriangleDAG`

Concrete checks for `evalGate`, `evalGate_eq`, `evalWire_gate_eq_evalPrefix`,
`evalPrefix_succ_last`, `circuit_to_triangleDAG`, `triangleDAG_to_circuit`,
`minMonotoneRealCircuitSize_eq_minTriangleDAGSize`, `circuitOfMonRealDAG`, and
`eval_circuitOfMonRealDAG`.
-/

public section

namespace CslibFrontierTests.RealWPluckTriangleDAG

open Cslib.Circuits.Monotone.RealWPluck

/-- `evalGate`, `evalGate_eq`, `evalWire_gate_eq_evalPrefix`, and `evalPrefix_succ_last` on a
1-gate OR (`max`) circuit on `Fin 2`. -/
example :
    let C : MonotoneRealCircuit 2 2 1 :=
      { gateFn := fun _ v => max (v 0) (v 1)
        gateMono := fun _ _ _ hab => max_le_max (hab 0) (hab 1)
        gateIn := fun _ j => if j = 0 then Wire.input 0 else Wire.input 1
        out := Wire.gate 0 }
    evalGate C {0} 0 = 1 ∧ evalGate C ∅ 0 = 0 ∧
      C.evalWire {0} (g := 1) (by decide) (Wire.gate ⟨0, by decide⟩) =
        C.evalPrefix {0} 1 (by decide) ⟨0, by decide⟩ ∧
      C.evalPrefix {0} 1 (by decide) ⟨0, by decide⟩ = 1 := by
  intro C
  refine ⟨?_, ?_, evalWire_gate_eq_evalPrefix C {0} (by decide) ⟨0, by decide⟩, ?_⟩
  · rw [evalGate_eq]
    simp [C, MonotoneRealCircuit.evalWire]
  · rw [evalGate_eq]
    simp [C, MonotoneRealCircuit.evalWire]
  · rw [evalPrefix_succ_last C {0} (by decide)]
    simp [C, MonotoneRealCircuit.evalWire]

/-- `minMonotoneRealCircuitSize_eq_minTriangleDAGSize` equates `minMonotoneRealCircuitSize` and
`minTriangleDAGSize`, and `circuit_to_triangleDAG` translates a size-`0` separating circuit on
`Fin 1`. -/
example :
    let U : Finset (Finset (Fin 1)) := {{0}}
    let V : Finset (Finset (Fin 1)) := {∅}
    (∃ S' ≤ 0, Nonempty (TriangleDAG 1 S' U V)) ∧
      minMonotoneRealCircuitSize U V = minTriangleDAGSize U V := by
  intro U V
  have hsep : ∀ x ∈ U, ∀ y ∈ V, ¬ x ⊆ y := by simp [U, V]
  let C : MonotoneRealCircuit 2 1 0 :=
    { gateFn := Fin.elim0
      gateMono := fun g => Fin.elim0 g
      gateIn := fun g => Fin.elim0 g
      out := Wire.input 0 }
  refine ⟨circuit_to_triangleDAG (by simp [U]) (by simp [V]) 0 ⟨C, ?_⟩,
    minMonotoneRealCircuitSize_eq_minTriangleDAGSize (by simp [U]) (by simp [V]) hsep⟩
  intro x hx y hy
  simp_all [C, U, V, MonotoneRealCircuit.eval, MonotoneRealCircuit.evalWire]

/-- `circuitOfMonRealDAG` preserves evaluation identically on `Fin 2` inputs
(`eval_circuitOfMonRealDAG`). -/
example :
    let D : Cslib.Logic.PL.CuttingPlanes.MonRealDAG 2 ℝ :=
      { size := 3
        hPos := by decide
        gates := fun t =>
          if h0 : t.val = 0 then .var 0 0 1 (by norm_num)
          else if h1 : t.val = 1 then .var 1 0 1 (by norm_num)
          else .bin ⟨0, by omega⟩ ⟨1, by omega⟩ min
            (fun _ _ _ _ h1 h2 => min_le_min h1 h2) }
    (circuitOfMonRealDAG D).eval {0, 1} = 1 ∧ (circuitOfMonRealDAG D).eval {0} = 0 := by
  intro D
  rw [eval_circuitOfMonRealDAG, eval_circuitOfMonRealDAG]
  have heval : ∀ (x : Fin 2 → Bool),
      D.eval x = min (if x 0 then (1 : ℝ) else 0) (if x 1 then (1 : ℝ) else 0) := by
    intro x
    have hroot : D.eval x = D.evalWire x ⟨2, by dsimp only [D]; decide⟩ := rfl
    have hbin := D.evalWire_bin x ⟨2, by dsimp only [D]; decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
      min (fun _ _ _ _ h1 h2 => min_le_min h1 h2) (by dsimp only [D]; rfl)
    have hv0 := D.evalWire_var x ⟨0, by dsimp only [D]; decide⟩ 0 0 1 (by norm_num)
      (by dsimp only [D]; rfl)
    have hv1 := D.evalWire_var x ⟨1, by dsimp only [D]; decide⟩ 1 0 1 (by norm_num)
      (by dsimp only [D]; rfl)
    rw [hroot, hbin, hv0, hv1]
  rw [heval, heval]
  simp

/-- `triangleDAG_to_circuit` converts a size-`0` Triangle-DAG into a separating circuit on
nonempty `U × V`, and also works without nonemptiness hypotheses when `U = ∅`. -/
example :
    let U : Finset (Finset (Fin 1)) := {{0}}
    let V : Finset (Finset (Fin 1)) := {∅}
    (∃ C : MonotoneRealCircuit 2 1 0, Separates C U V) ∧
      (∃ C : MonotoneRealCircuit 2 1 0, Separates C ∅ {∅}) := by
  intro U V
  let T : TriangleDAG 1 0 U V :=
    { left := fun g => Fin.elim0 g
      right := fun g => Fin.elim0 g
      upper := fun g => Fin.elim0 g
      lower := fun g => Fin.elim0 g
      out := Sum.inl 0
      cover_step := fun g => Fin.elim0 g
      cover_root := fun x hx y hy => by
        rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
        simp }
  let Tempty : TriangleDAG 1 0 (∅ : Finset (Finset (Fin 1))) {∅} :=
    { left := fun g => Fin.elim0 g
      right := fun g => Fin.elim0 g
      upper := fun g => Fin.elim0 g
      lower := fun g => Fin.elim0 g
      out := Sum.inl 0
      cover_step := fun g => Fin.elim0 g
      cover_root := fun _ hx => absurd hx (Finset.notMem_empty _) }
  exact ⟨triangleDAG_to_circuit T, triangleDAG_to_circuit Tempty⟩

end CslibFrontierTests.RealWPluckTriangleDAG
