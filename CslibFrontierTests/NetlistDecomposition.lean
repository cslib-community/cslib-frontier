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
  by two parts, a local branch that refers to a missing local node (which the renaming would send
  to the ground), an input map out of range, a probe assigned to a part that does not contain
  it, and a current probe on a branch beyond its part.
* **Scaling**: an RC ladder held in a single part with every node a terminal, which exercises the
  per-part scans of node maps, terminals and renamings on one large part.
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

/-- The decomposition is accepted for the netlist read from `rcText`, through the reading
`rcText_parse`. -/
example : (parse rcText).toOption.map (rcDec.check ·) = some true := by
  rw [rcText_parse]
  exact congrArg some rcDec_check

/-- The trajectories of the RC filter are the joins of its two parts. -/
example (u : ℝ → Fin 1 → ℝ) (Φ : ℝ → Fin 2 → ℝ) (I : ℝ → Fin 3 → ℝ) (s : Set ℝ) :
    rcParsed.netlist.IsTrajectoryOn u Φ I s ↔
      IsJoinOn rcDec.part 2 u Φ (rcDec.restrictPot Φ) (rcDec.restrictCur I) s :=
  Decomposition.isTrajectoryOn_iff_isJoinOn rcDec_check

/-- The probe may equally be read in the first part, where `/out` is local node `2`. -/
example : ({ rcDec with probes := [⟨0, .voltage 2 0⟩] } : Decomposition).check rcParsed = true := by
  decide +kernel

/-! ### RLC low-pass filter -/

/-- The inductor and capacitor of the RLC filter, on `Net-_R1-Pad2_` and `/out`, with terminal
`Net-_R1-Pad2_`. -/
def lpLoad : DecompositionPart where
  netlist := { nodes := 2, inputs := 0
               branches := [⟨1, 2, .inductor (1/100)⟩, ⟨2, 0, .capacitor (1/10000000)⟩] }
  terminals := [1]
  nodeMap := [2, 3]
  inputMap := []
  branchMap := [2, 3]

/-- A decomposition of the RLC filter: the source and resistor form the same part `rcSource` as in
the RC filter, on `/in` and `Net-_R1-Pad2_` with terminal `Net-_R1-Pad2_`. Both probes (`v(/out)`
and the current of `L1`) are read in the second part. -/
def lpDec : Decomposition where
  parts := [rcSource, lpLoad]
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

/-- A local branch that refers to a missing local node: the capacitor's ground terminal `0`
becomes `2`, beyond the part's single node. Without the well-formedness check of the part, the
renaming would send `2` to the ground and the branch would be accepted. -/
example : Decomposition.validate rcParsed
    { rcDec with parts := [rcSource, { rcLoad with
        netlist := { rcLoad.netlist with branches := [⟨1, 2, .capacitor (1/1000000)⟩] } }] } =
    some "part 1: a branch refers to a missing local node or input, or has a \
      nonpositive value" := by
  decide +kernel

/-- An input map that sends the source's port beyond the inputs of the netlist. -/
example : Decomposition.validate rcParsed
    { rcDec with parts := [{ rcSource with inputMap := [1] }, rcLoad] } =
    some "part 0: input map sends a port out of range" := by decide +kernel

/-- A probe assigned to a part that does not contain it: `v(/out)` is not the current of the
capacitor. -/
example : Decomposition.validate rcParsed { rcDec with probes := [⟨1, .current 0⟩] } =
    some "probe 0 is not in part 1" := by decide +kernel

/-- A current probe on a branch that its part does not have: the capacitor's part has one branch,
and the renaming alone would read branch `5` as the global branch `0`, the probe of `N`. -/
example : Decomposition.validate { rcParsed with probes := [.current 0] }
    { rcDec with probes := [⟨1, .current 5⟩] } = some "probe 0 is not in part 1" := by
  decide +kernel

/-! ### Scaling: one growing part -/

/-- An RC ladder of `n` sections: a source on node `1`, and for each section `k` a resistor from
node `k + 1` to node `k + 2` and a capacitor from node `k + 2` to the ground. Names are left
empty: they are used only in messages. -/
def ladder (n : ℕ) : ParsedNetlist where
  netlist := { nodes := n + 1, inputs := 1
               branches := ⟨1, 0, .voltageSource 0 (some 0)⟩ :: (List.range n).flatMap fun k =>
                 [⟨k + 1, k + 2, .resistor 1000⟩, ⟨k + 2, 0, .capacitor 1⟩] }
  probes := [.voltage (n + 1) 0]
  nodeNames := []
  branchNames := []

/-- The whole ladder as a single part, with every node a terminal, listed in decreasing order. -/
def ladderPart (n : ℕ) : DecompositionPart where
  netlist := (ladder n).netlist
  terminals := (List.range (n + 1)).reverse.map (· + 1)
  nodeMap := (List.range (n + 1)).map (· + 1)
  inputMap := [0]
  branchMap := List.range (2 * n + 1)

/-- The decomposition of the ladder into its single part. -/
def ladderDec (n : ℕ) : Decomposition where
  parts := [ladderPart n]
  probes := [⟨0, .voltage (n + 1) 0⟩]

/-- A ladder of `200` sections (`401` branches, `201` nodes and terminals) in one part. -/
example : (ladderDec 200).check (ladder 200) = true := by decide +kernel

end CslibFrontierTests.NetlistDecomposition
