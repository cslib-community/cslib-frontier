/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import all CslibFrontierTests.NetlistText
import CslibFrontier.Languages.Electrical.NetlistDecomposition

/-! # Tests for the decomposition checker

Every check below is evaluated by the kernel (`decide +kernel`).

* **RC low-pass filter** (`rcText` of `CslibFrontierTests.NetlistText`): the source and the
  resistor form one part, the capacitor another, joined at the terminal `/out`; the probe
  `v(/out)` is read in the capacitor's part (`rcDec`), or equally in the first part.
* **RLC low-pass filter** (`lpText`): the source and the resistor form one part, the inductor and
  the capacitor another, joined at `Net-_R1-Pad2_`; both probes are read in the second part.
* **Rejections**, each with its message: a missing branch, a duplicated branch, a non-injective
  node map, a shared node that one part does not declare as a terminal, a non-terminal node used
  by two parts, and a probe assigned to a part that does not contain it.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.NetlistDecomposition

open Cslib.Electrical Cslib.Electrical.Text CslibFrontierTests.NetlistText

/-! ### RC low-pass filter -/

/-- The source and resistor of the RC filter, on the nodes `/in` and `/out`, with terminal
`/out`. -/
def rcSource : DecompositionPart where
  netlist := { nodes := 2, inputs := 1
               branches := [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨1, 2, .resistor 1000⟩] }
  terminals := [2]
  nodeMap := [1, 2]
  inputMap := [0]
  branchMap := [0, 1]

/-- The capacitor of the RC filter, on the node `/out`, which is its terminal. -/
def rcLoad : DecompositionPart where
  netlist := { nodes := 1, inputs := 0, branches := [⟨1, 0, .capacitor (1/1000000)⟩] }
  terminals := [1]
  nodeMap := [2]
  inputMap := []
  branchMap := [2]

/-- A decomposition of the RC filter, with the probe `v(/out)` read in the capacitor's part. -/
def rcDec : Decomposition where
  parts := [rcSource, rcLoad]
  probes := [⟨1, .voltage 1 0⟩]

/-- The decomposition is accepted for the netlist read from `rcText`. -/
theorem rcDec_check : rcDec.check rcParsed = true := by decide +kernel

example : (parse rcText).toOption.map (rcDec.check ·) = some true := by decide +kernel

/-- The trajectories of the RC filter are the joins of its two parts. -/
example (u : ℝ → Fin 1 → ℝ) (Φ : ℝ → Fin 2 → ℝ) (I : ℝ → Fin 3 → ℝ) (s : Set ℝ) :
    rcParsed.netlist.IsTrajectoryOn u Φ I s ↔
      IsJoinOn rcDec.part 2 u Φ (rcDec.restrictPot Φ) (rcDec.restrictCur I) s :=
  Decomposition.isTrajectoryOn_iff_isJoinOn rcDec_check

/-- The probe may equally be read in the first part, where `/out` is local node `2`. -/
example : ({ rcDec with probes := [⟨0, .voltage 2 0⟩] } : Decomposition).check rcParsed = true := by
  decide +kernel

/-! ### RLC low-pass filter -/

/-- The source and resistor of the RLC filter, on `/in` and `Net-_R1-Pad2_`, with terminal
`Net-_R1-Pad2_`. -/
def lpSource : DecompositionPart where
  netlist := { nodes := 2, inputs := 1
               branches := [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨1, 2, .resistor 1000⟩] }
  terminals := [2]
  nodeMap := [1, 2]
  inputMap := [0]
  branchMap := [0, 1]

/-- The inductor and capacitor of the RLC filter, on `Net-_R1-Pad2_` and `/out`, with terminal
`Net-_R1-Pad2_`. -/
def lpLoad : DecompositionPart where
  netlist := { nodes := 2, inputs := 0
               branches := [⟨1, 2, .inductor (1/100)⟩, ⟨2, 0, .capacitor (1/10000000)⟩] }
  terminals := [1]
  nodeMap := [2, 3]
  inputMap := []
  branchMap := [2, 3]

/-- A decomposition of the RLC filter, with both probes (`v(/out)` and the current of `L1`) read
in the second part. -/
def lpDec : Decomposition where
  parts := [lpSource, lpLoad]
  probes := [⟨1, .voltage 2 0⟩, ⟨1, .current 0⟩]

/-- The decomposition is accepted for the netlist read from `lpText`. -/
theorem lpDec_check : (parse lpText).toOption.map (lpDec.check ·) = some true := by decide +kernel

/-! ### Rejections, with their messages -/

/-- A missing branch: the capacitor is left out. -/
example : Decomposition.validate rcParsed
    { rcDec with parts := [rcSource, { rcLoad with
        netlist := { rcLoad.netlist with branches := [] }, branchMap := [] }] } =
    some "missing branch C1" := by decide +kernel

/-- A duplicated branch: the source appears twice in the first part. -/
example : Decomposition.validate rcParsed
    { rcDec with parts := [{ rcSource with
        netlist := { rcSource.netlist with branches := rcSource.netlist.branches ++
          [⟨1, 0, .voltageSource 0 (some 0)⟩] }, branchMap := [0, 1, 0] }, rcLoad] } =
    some "duplicated branch V1" := by decide +kernel

/-- A non-injective node map. -/
example : Decomposition.validate rcParsed
    { rcDec with parts := [{ rcSource with nodeMap := [1, 1] }, rcLoad] } =
    some "part 0: node map is not injective" := by decide +kernel

/-- An undeclared shared node: `/out` is used by both parts but is not a terminal of the
first. -/
example : Decomposition.validate rcParsed
    { rcDec with parts := [{ rcSource with terminals := [] }, rcLoad] } =
    some "shared node /out is not a terminal of part 0" := by decide +kernel

/-- A non-terminal node used by two parts: `/out` is a terminal of neither. -/
example : Decomposition.validate rcParsed
    { rcDec with parts := [{ rcSource with terminals := [] }, { rcLoad with terminals := [] }] } =
    some "non-terminal node used by two parts: /out" := by decide +kernel

/-- A probe assigned to a part that does not contain it: `v(/out)` is not the current of the
capacitor. -/
example : Decomposition.validate rcParsed { rcDec with probes := [⟨1, .current 0⟩] } =
    some "probe 0 is not in part 1" := by decide +kernel

end CslibFrontierTests.NetlistDecomposition
