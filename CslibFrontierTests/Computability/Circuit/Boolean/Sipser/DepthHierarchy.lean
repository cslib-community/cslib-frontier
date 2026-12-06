/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Sipser.DepthHierarchy

/-!
# Tests for Fixed-Depth Exponential Sipser Lower Bounds and the AC⁰ Depth Hierarchy

Client-level concrete witnesses using ordinary `import` (not `import all`) for
`CslibFrontier.Computability.Circuit.Boolean.Sipser.DepthHierarchy`:

* Concrete evaluations of `altTree` and `altTreeCircuit` at depths 2 (both polarities) and 3,
  with linear size and exact depth bounds.
* Concrete values and boundary checks (`s = 0`, `s = 1`, `s = 2`) for `sipserWidths`, `sipserExp`,
  `sipserConst`, `strictMono_treeLeaves_sipserWidths`, and `treeLeaves_sipserWidths_le`.
* Concrete non-vacuity lower-bound instantiations (`two_pow_le_size_of_computes_sipser`,
  `two_pow_le_size_of_computes_sipser_of_depth_le`,
  `two_pow_le_size_of_computes_sipser_of_depthOne_shallow`, `two_rpow_le_size_of_computes_sipser`),
  and concrete strict hierarchy witnesses for `AC0Depth` and `AC0GateDepth`.
-/

namespace CslibFrontierTests.Computability.Circuit.Boolean.Sipser.DepthHierarchy

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Sipser
  Cslib.DecisionTree

/-! ### Section 1: Concrete Alternating Tree Evaluations and Circuit Upper Bounds -/

example :
    treeLeaves [2, 2] = 4 ∧
      altTree true [2, 2] ![true, true, false, false] = true ∧
      altTree true [2, 2] ![true, false, true, false] = false ∧
      altTree false [2, 2] ![true, false, false, true] = true ∧
      altTree false [2, 2] ![true, true, false, false] = false := by
  decide

example :
    treeLeaves [2, 2, 2] = 8 ∧
      altTree true [2, 2, 2]
        ![true, true, false, false, false, false, true, true] = true ∧
      altTree true [2, 2, 2]
        ![true, true, false, false, true, false, false, true] = false := by
  decide

example :
    (altTreeCircuit true [2, 2]).eval Unbounded.interpretation
        (![true, true, false, false] : BitString (treeLeaves [2, 2])) 0 = true ∧
      (altTreeCircuit true [2, 2]).size ≤ 4 ∧
      (altTreeCircuit true [2, 2]).depth ≤ 2 ∧
      (altTreeCircuit true [2, 2, 2]).depth ≤ 3 ∧
      (altTreeCircuit true [2, 2, 2]).depthWith Unbounded.andOrCost ≤ 3 :=
  ⟨(eval_altTreeCircuit true [2, 2] _).trans (by decide),
    size_altTreeCircuit_le true (by decide),
    depth_altTreeCircuit_le true [2, 2],
    depth_altTreeCircuit_le true [2, 2, 2],
    depthWith_altTreeCircuit_le true [2, 2, 2]⟩

/-! ### Section 2: Concrete Width Schedule and Boundary Checks -/

example :
    sipserWidths 2 0 = [2, 2] ∧
      (sipserWidths 3 2).length = 4 ∧
      sipserExp 0 = 2 ∧ sipserExp 1 = 8 ∧ sipserExp 2 = 20 ∧
      sipserConst 0 = 1 ∧ sipserConst 1 = 160 ∧
      treeLeaves (sipserWidths 0 2) = 0 ∧
      treeLeaves (sipserWidths 0 1) < treeLeaves (sipserWidths 1 1) ∧
      treeLeaves (sipserWidths 1 1) ≤ (sipserConst 1 * 1) ^ sipserExp 1 ∧
      treeLeaves (sipserWidths 2 1) ≤ (sipserConst 1 * 2) ^ sipserExp 1 :=
  ⟨rfl, length_sipserWidths 3 2, rfl, rfl, rfl, rfl, rfl,
    treeLeaves_sipserWidths_zero 2,
    strictMono_treeLeaves_sipserWidths 1 (by decide),
    treeLeaves_sipserWidths_le 1 1,
    treeLeaves_sipserWidths_le 2 1⟩

/-! ### Section 3: Concrete Lower-Bound and Strict Hierarchy Witnesses -/

example {C : Circuit Unbounded.signature (treeLeaves (sipserWidths 3 1)) 1}
    (hC : C.Computes Unbounded.interpretation (single (altTree true (sipserWidths 3 1))))
    (hd : C.depthWith Unbounded.andOrCost ≤ 2) :
    8 ≤ C.size ∧
      (2 : ℝ) ^ ((treeLeaves (sipserWidths 3 1) : ℝ) ^ ((8 : ℝ)⁻¹) / 160) ≤ C.size :=
  ⟨two_pow_le_size_of_computes_sipser (d := 3) (s := 3) (by decide) (by decide) true hC hd,
    two_rpow_le_size_of_computes_sipser (d := 3) (s := 3) (by decide) (by decide) true hC hd⟩

example {C : Circuit Unbounded.signature (treeLeaves (sipserWidths 2 2)) 1}
    (hC : C.Computes Unbounded.interpretation (single (altTree false (sipserWidths 2 2))))
    (hd : C.depth ≤ 3) :
    4 ≤ C.size :=
  two_pow_le_size_of_computes_sipser_of_depth_le (d := 4) (s := 2) (by decide) (by decide) false
    hC hd

example {C : Circuit Unbounded.signature (treeLeaves (sipserWidths 2 1)) 1}
    (hC : C.Computes Unbounded.interpretation (single (altTree true (sipserWidths 2 1))))
    (hd : C.depthWith Unbounded.andOrCost ≤ 3)
    (h1 : ∀ idx, C.program.depthsWith Unbounded.andOrCost idx ≤ 1 →
      Shallow 2 PartialAssignment.empty fun x =>
        C.program.eval Unbounded.interpretation x idx) :
    4 ≤ C.size :=
  two_pow_le_size_of_computes_sipser_of_depthOne_shallow (d := 3) (s := 2) (by decide) (by decide)
    true hC hd h1

example :
    AC0Depth 0 ⊂ AC0Depth 1 ∧
      AC0Depth 2 ⊂ AC0Depth 3 ∧
      AC0Depth 1 ⊂ AC0Depth 5 ∧
      AC0GateDepth 0 ⊂ AC0GateDepth 4 ∧
      sipserLang 3 ∈ AC0GateDepth 3 ∧
      sipserLang 3 ∉ AC0Depth 2 ∧
      sipserLang 3 ∈ AC0 :=
  ⟨AC0Depth_ssubset_succ 0,
    AC0Depth_ssubset_succ 2,
    AC0Depth_ssubset_of_lt (by decide),
    AC0GateDepth_ssubset_of_lt (by decide),
    sipserLang_mem_AC0GateDepth (by decide),
    sipserLang_notMem_AC0Depth (d := 2) (by decide),
    iUnion_AC0GateDepth_eq_AC0 ▸ Set.mem_iUnion.2 ⟨3, sipserLang_mem_AC0GateDepth (by decide)⟩⟩

end CslibFrontierTests.Computability.Circuit.Boolean.Sipser.DepthHierarchy
