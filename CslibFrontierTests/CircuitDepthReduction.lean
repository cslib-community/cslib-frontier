/-
Copyright (c) 2026 Uladzislau Artsemyeu, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import Cslib.Computability.Circuit.Boolean.Basic
import CslibFrontier.Computability.Circuit.DepthReduction
import CslibFrontier.Computability.Circuit.Pebbling
import CslibFrontier.Computability.Pebbling.Map
import CslibFrontier.Computability.Pebbling.Pyramid
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

/-!
# Tests for Valiant depth reduction and register pebbling on straight-line programs

Module-encapsulated client tests exercising `Program.valiantDepthReduction`,
`Program.exists_cutProgram`, `Program.exists_depthReduced_program`, and Cook's pyramid pebbling
register lower bound on `(x₀ ∧ x₁) ∧ (x₁ ∧ x₂)`.
-/

set_option linter.privateModule false

namespace Cslib.Circuits.Tests.DepthReduction

open Cslib.Circuits.Boolean

/-! ### `k = 0` empty program boundary -/

example :
    ∃ cut : Finset (Fin 0),
      cut.card ≤ 2 * 0 * 0 / 0 ∧
      ∀ w : Wire 2 0, (Program.empty : Program signature 2 0).residualWireDepths cut w ≤ 2 ^ 0 :=
  (Program.empty : Program signature 2 0).valiantDepthReduction trivial (by decide) (by decide)

/-! ### `0`-ary constant gate depth convention and residual depth behavior -/

private def constThenNotProg : Program signature 1 2 :=
  ((Program.empty : Program signature 1 0).gate
      ⟨Boolean.Op.const true, Fin.elim0⟩).gate
    ⟨Boolean.Op.not, fun _ => Wire.gate ⟨0, by decide⟩⟩

example : constThenNotProg.residualWireDepths ∅ (.gate ⟨0, by decide⟩) = 1 := by
  rw [Program.residualWireDepths_empty]
  decide

example : constThenNotProg.residualWireDepths ∅ (.gate ⟨1, by decide⟩) = 2 := by
  rw [Program.residualWireDepths_empty]
  decide

example :
    ∃ cut : Finset (Fin 2),
      cut.card ≤ 1 * 1 * 2 / 2 ∧
      ∀ w : Wire 1 2, constThenNotProg.residualWireDepths cut w ≤ 2 ^ (2 - 1) :=
  constThenNotProg.valiantDepthReduction (by decide) (by decide) (by decide)

/-! ### Semantic cut program and concrete Boolean trace check -/

private def twoLayerProg : Program signature 2 2 :=
  ((Program.empty : Program signature 2 0).gate
      ⟨Boolean.Op.and, fun i => if i = 0 then Wire.input 0 else Wire.input 1⟩).gate
    ⟨Boolean.Op.or, fun i => if i = 0 then Wire.gate ⟨0, by decide⟩ else Wire.input 0⟩

example :
    let cut : Finset (Fin 2) := {⟨0, by decide⟩}
    ∃ (q : Program signature (2 + cut.card) (2 - cut.card))
      (wireMap : Wire 2 2 → Wire (2 + cut.card) (2 - cut.card))
      (cutGate : Fin cut.card → Fin 2),
      q.FanInAtMost 2 ∧
      q.depth ≤ 1 ∧
      q.trace interpretation
          (Fin.append (fun i => i == 0) (fun j => twoLayerProg.eval interpretation
            (fun i => i == 0) (cutGate j)))
          (wireMap (.gate ⟨1, by decide⟩)) =
        twoLayerProg.trace interpretation (fun i => i == 0) (.gate ⟨1, by decide⟩) := by
  intro cut
  obtain ⟨q, wireMap, cutGate, _, hFan, hDepth, hSurj, hTrace⟩ :=
    twoLayerProg.exists_cutProgram cut
  refine ⟨q, wireMap, cutGate, hFan 2 (by decide), ?_,
    hTrace interpretation (fun i => i == 0) (.gate ⟨1, by decide⟩)⟩
  rw [Program.depth_le_iff]
  intro k
  obtain ⟨j, hj⟩ := hSurj k
  rw [← Program.wireDepths_gateWire, ← hj, hDepth]
  have hBound : ∀ a : Fin 2, twoLayerProg.residualWireDepths cut (.gate a) ≤ 1 := by
    decide
  exact hBound j

example :
    ∃ (m : ℕ) (q : Program signature (2 + m) (2 - m))
      (wireMap : Wire 2 2 → Wire (2 + m) (2 - m)) (cutGate : Fin m → Fin 2),
      m ≤ 2 * 1 * 2 / 2 ∧ q.FanInAtMost 2 ∧ q.depth ≤ 2 ^ (2 - 1) ∧
      q.trace interpretation
          (Fin.append (fun i => i == 0) (fun j => twoLayerProg.eval interpretation
            (fun i => i == 0) (cutGate j)))
          (wireMap (.gate ⟨1, by decide⟩)) = true := by
  obtain ⟨m, q, wireMap, cutGate, hm, hFan, hDepth, hTrace⟩ :=
    twoLayerProg.exists_depthReduced_program (r := 2) (k := 2) (t := 1)
      (by decide) (by decide) (by decide)
  refine ⟨m, q, wireMap, cutGate, hm, hFan, hDepth, ?_⟩
  rw [hTrace interpretation (fun i => i == 0) (.gate ⟨1, by decide⟩)]
  decide

example :
    ∃ (m : ℕ) (q : Program signature (2 + m) (2 - m))
      (wireMap : Wire 2 2 → Wire (2 + m) (2 - m)) (cutGate : Fin m → Fin 2),
      m ≤ 2 * 2 * 2 / 2 ∧ q.FanInAtMost 2 ∧ q.depth ≤ 2 ^ (2 - 2) ∧
      q.trace interpretation
          (Fin.append (fun _ => false) (fun j => twoLayerProg.eval interpretation
            (fun _ => false) (cutGate j)))
          (wireMap (.gate ⟨1, by decide⟩)) = false := by
  obtain ⟨m, q, wireMap, cutGate, hm, hFan, hDepth, hTrace⟩ :=
    twoLayerProg.exists_depthReduced_program (r := 2) (k := 2) (t := 2)
      (by decide) (by decide) (by decide)
  refine ⟨m, q, wireMap, cutGate, hm, hFan, hDepth, ?_⟩
  rw [hTrace interpretation (fun _ => false) (.gate ⟨1, by decide⟩)]
  decide

end Cslib.Circuits.Tests.DepthReduction

namespace CslibFrontierTests.CircuitPebbling

open Cslib Cslib.Circuits Cslib.Pebbling

/-- A conjunction gate reading two wires. -/
def andLine {g : ℕ} (a b : Wire 3 g) : Line Boolean.signature 3 g :=
  ⟨.and, ![a, b]⟩

/-- `(x₀ ∧ x₁) ∧ (x₁ ∧ x₂)` as a three-gate straight-line program. -/
def pyr : Program Boolean.signature 3 3 :=
  ((Program.empty.gate (andLine (.input 0) (.input 1))).gate
    (andLine (.input 1) (.input 2))).gate (andLine (.gate 0) (.gate 1))


/-- The adjacency of the computation DAG of `pyr`, decided by evaluation. -/
example : pyr.dag.Adj (.gate 0) (.gate 2) ∧ pyr.dag.Adj (.input 1) (.gate 0) ∧
    ¬ pyr.dag.Adj (.input 0) (.gate 1) := by
  simp only [Program.dag_adj_gate]
  decide

/-- The wires of `pyr` as vertices of `Π_2`. -/
def toPyramid : Wire 3 3 → PyramidVertex 2
  | .input i => ⟨0, i.val, by have := i.isLt; omega⟩
  | .gate j => if h : j.val < 2 then ⟨1, j.val, by omega⟩ else ⟨2, 0, by omega⟩

/-- The vertices of `Π_2` as wires of `pyr`. -/
def ofPyramid (v : PyramidVertex 2) : Wire 3 3 :=
  if v.level = 0 then .input ⟨v.pos, by have := v.le; omega⟩
  else if v.level = 1 then .gate ⟨v.pos, by have := v.le; omega⟩
  else .gate 2

/-- The wires of `pyr` are the vertices of `Π_2`. -/
def wireEquiv : Wire 3 3 ≃ PyramidVertex 2 where
  toFun := toPyramid
  invFun := ofPyramid
  left_inv := by decide
  right_inv := by
    rintro ⟨l, q, h⟩
    have hl : l ≤ 2 := by omega
    have hq : q ≤ 2 := by omega
    interval_cases l <;> interval_cases q <;> first | rfl | omega

/-- `wireEquiv` is an isomorphism from the computation DAG of `pyr` onto `Π_2`. -/
theorem wireEquiv_adj (u v : Wire 3 3) :
    (pyramid 2).Adj (wireEquiv u) (wireEquiv v) ↔ pyr.dag.Adj u v := by
  revert u v
  simp only [pyramid_adj, Program.dag_adj]
  decide

/-- `wireEquiv` as a relation isomorphism between the computation DAG of `pyr` and `Π_2`. -/
def wireIso : pyr.dag.Adj ≃r (pyramid 2).Adj := ⟨wireEquiv, wireEquiv_adj _ _⟩

/-- Three registers do not suffice to evaluate the output of `pyr`, for any interpretation,
input and initial register contents. -/
example {U : Type} (I : Interpretation Boolean.signature U) (x : Fin 3 → U)
    (r₀ : Wire 3 3 → U) : ¬ pyr.EvaluatesInRegisters I x r₀ 3 (.gate 2) := by
  rw [Program.evaluatesInRegisters_iff_blackPebblable,
    ← blackPebblable_relIso_iff wireIso]
  intro h
  exact absurd (PyramidVertex.le_of_blackPebblable (by decide) h) (by decide)

/-- The least number of registers evaluating the output of `pyr` is four. -/
example {U : Type} (I : Interpretation Boolean.signature U) (x : Fin 3 → U)
    (r₀ : Wire 3 3 → U) : sInf {s | pyr.EvaluatesInRegisters I x r₀ s (.gate 2)} = 4 := by
  have h : ((sInf {s : ℕ | pyr.EvaluatesInRegisters I x r₀ s (.gate 2)} : ℕ) : ℕ∞) = 4 := by
    rw [Program.sInf_evaluatesInRegisters, ← blackPebblingPrice_relIso wireIso]
    exact blackPebblingPrice_pyramid_top (by decide)
  exact_mod_cast h

/-- A four-register evaluation over the Booleans holds the true output value. -/
example : ∃ ms d, (pyr.registerLTS Boolean.interpretation ![true, false, true] 4).MTr
    (∅, fun _ => false) ms d ∧ .gate 2 ∈ d.1 ∧ d.2 (.gate 2) = false := by
  have h : pyr.EvaluatesInRegisters Boolean.interpretation ![true, false, true] (fun _ => false) 4
      (.gate 2) := by
    rw [Program.evaluatesInRegisters_iff_blackPebblable,
      ← blackPebblable_relIso_iff wireIso]
    exact blackPebblable_pyramid (PyramidVertex.top 2)
  obtain ⟨ms, d, hd, hw, hv⟩ := h.exists_eq_trace
  exact ⟨ms, d, hd, hw, hv.trans (by decide)⟩

end CslibFrontierTests.CircuitPebbling
