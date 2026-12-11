/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Electrical.DCCertificate
import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination

/-! # Tests for negative certificates of the DC equations

* **Floating node** (`capFloat`): a 1 V source on node 1 and `C = 1 F` from node 1 to node 2.
  Node 2 is attached only through the capacitor, which is open at DC, so its potential is not
  determined: every real number is `φ₂` at some operating point.
* **Current source into a capacitor** (`iCap`): 1 A into `C = 1 F`. At DC the capacitor is open
  and the source current has nowhere to go: the contradiction `w = (1, 1, 1)` is accepted and
  there is no operating point. The weighted sum involves the capacitor's derivative term, and in
  fact the ramp `φ₁ = t` is a trajectory, so every trajectory-level contradiction is rejected.
* **An input port** (`driven`): a source `v = 1 + u₀[0]` driven by input port 0, in parallel with
  a fixed 2 V source. The same weighted contradiction `w = (0, 1, -1)` is rejected at the input
  `u₀ = 1`, where the two sources agree, and accepted at `u₀ = 2`, so the checks read the input
  term `G u₀`. At `u₀ = 1` the circulating current is not determined (an accepted ambiguity
  certificate), and at `u₀ = 2` there is no operating point.
* **Untrusted generation**: Bareiss elimination (`ratKernelBasis`, `ratSolve`) produces the
  certificates of these tests and of the parallel voltage sources of `CircuitMNA.lean`, and the
  checkers accept them.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.CircuitDCCertificate

open Set Cslib.Electrical Cslib.LinearAlgebra Mathlib.Tactic.Matrix

/-! ### A node attached only through a capacitor -/

/-- A 1 V source from node 1 to ground and `C = 1 F` from node 1 to node 2. -/
abbrev capFloat : Netlist where
  nodes := 2
  inputs := 0
  branches := [⟨1, 0, .voltageSource 1 none⟩, ⟨1, 2, .capacitor 1⟩]

/-- The operating point `φ = (1, 0)`, `i = 0`, and the direction that moves `φ₂` alone. -/
def capFloatCert : DCAmbiguityCert := ⟨[1, 0, 0, 0], [0, 1, 0, 0]⟩

theorem capFloat_check : capFloat.check = true := by decide +kernel

theorem capFloatCert_check : capFloat.checkDCAmbiguity [] (.voltage 2 0) capFloatCert = true := by
  decide +kernel

/-- **The potential of node 2 is not determined by the DC equations.** -/
theorem capFloat_ambiguous (y : ℝ) :
    ∃ φ₀ i₀, capFloat.IsTrajectoryOn (fun _ => realOfList capFloat.inputs [])
      (fun _ => φ₀) (fun _ => i₀) (Ici 0) ∧ (Probe.voltage 2 0).eval φ₀ i₀ = y :=
  capFloat.exists_isTrajectoryOn_const_eval_eq_of_checkDCAmbiguity capFloat_check
    capFloatCert_check (uniqueDiffOn_Ici 0) y

/-! ### A current source into a capacitor -/

/-- A 1 A source from ground into node 1, and `C = 1 F` from node 1 to ground. -/
abbrev iCap : Netlist where
  nodes := 1
  inputs := 0
  branches := [⟨0, 1, .currentSource 1 none⟩, ⟨1, 0, .capacitor 1⟩]

theorem iCap_check : iCap.check = true := by decide +kernel

/-- KCL at node 1, the source row and the capacitor row, summed: `0 = 1`. -/
theorem iCap_contradiction : iCap.checkDCContradiction [] [1, 1, 1] = true := by decide +kernel

/-- **No operating point.** -/
theorem iCap_no_operating_point (φ₀ : Fin iCap.nodes → ℝ) (i₀ : Fin iCap.branches.length → ℝ) :
    ¬ iCap.IsTrajectoryOn (fun _ => realOfList iCap.inputs []) (fun _ => φ₀) (fun _ => i₀)
      (Ici 0) :=
  iCap.not_isTrajectoryOn_const_of_checkDCContradiction iCap_check iCap_contradiction
    (uniqueDiffOn_Ici 0) nonempty_Ici φ₀ i₀

/-- The ramp `φ₁ = t`, with `1 A` through both branches, is a trajectory. -/
theorem iCap_ramp : iCap.IsTrajectoryOn 0 (fun t _ => t) (fun _ => ![1, 1]) (Ici 0) := by
  constructor
  · intro t _ k
    fin_cases k
    erw [Fin.sum_univ_two]
    simp [Branch.incidence]
  · intro t _ b
    fin_cases b
    · simp [iCap, Element.Law, inputValue]
    · simp only [iCap, Element.Law, potential]
      simpa using (hasDerivAt_id' t).hasDerivWithinAt

/-- **Every trajectory-level contradiction is rejected**, since a trajectory exists. -/
theorem iCap_no_trajectory_contradiction (w : List ℚ) :
    iCap.checkTrajectoryContradiction [] w = false := by
  by_contra hw
  exact Netlist.IsTrajectoryOn.input_ne_of_checkTrajectoryContradiction iCap_check
    (Bool.eq_true_of_not_eq_false hw) (uniqueDiffOn_Ici 0) iCap_ramp self_mem_Ici
    (Subsingleton.elim _ _)

/-! ### A source driven by an input port -/

/-- A source `v = 1 + u₀[0]` from node 1 to ground, driven by input port 0, in parallel with a
fixed 2 V source. -/
abbrev driven : Netlist where
  nodes := 1
  inputs := 1
  branches := [⟨1, 0, .voltageSource 1 (some 0)⟩, ⟨1, 0, .voltageSource 2 none⟩]

theorem driven_check : driven.check = true := by decide +kernel

/-- At the input `1` the two sources agree: the branch rows, subtracted, give `0 = 0`. -/
example : driven.checkDCContradiction [1] [0, 1, -1] = false := by decide +kernel

/-- At the input `2` the same weights give `0 = 3 - 2`. -/
theorem driven_contradiction : driven.checkDCContradiction [2] [0, 1, -1] = true := by
  decide +kernel

/-- **No operating point at the input `2`.** -/
theorem driven_no_operating_point (φ₀ : Fin driven.nodes → ℝ)
    (i₀ : Fin driven.branches.length → ℝ) :
    ¬ driven.IsTrajectoryOn (fun _ => realOfList driven.inputs [2]) (fun _ => φ₀) (fun _ => i₀)
      (Ici 0) :=
  driven.not_isTrajectoryOn_const_of_checkDCContradiction driven_check driven_contradiction
    (uniqueDiffOn_Ici 0) nonempty_Ici φ₀ i₀

/-- At the input `1`: the operating point `φ₁ = 2`, `i = 0`, and a current circulating through
the two sources. -/
def drivenCert : DCAmbiguityCert := ⟨[2, 0, 0], [0, 1, -1]⟩

theorem drivenCert_check : driven.checkDCAmbiguity [1] (.current 0) drivenCert = true := by
  decide +kernel

/-- The same certificate at the input `2`: its point is not a solution. -/
example : driven.checkDCAmbiguity [2] (.current 0) drivenCert = false := by decide +kernel

/-- **The current of the driven source is not determined at the input `1`.** -/
theorem driven_ambiguous (y : ℝ) :
    ∃ φ₀ i₀, driven.IsTrajectoryOn (fun _ => realOfList driven.inputs [1])
      (fun _ => φ₀) (fun _ => i₀) (Ici 0) ∧ (Probe.current 0).eval φ₀ i₀ = y :=
  driven.exists_isTrajectoryOn_const_eval_eq_of_checkDCAmbiguity driven_check
    drivenCert_check (uniqueDiffOn_Ici 0) y

/-! ### Untrusted generation by Bareiss elimination -/

/-- A contradiction vector from a basis of the left null space of `F`. -/
def contradictionWitness (c : Netlist) (u₀ : List ℚ) : Option (List ℚ) :=
  (ratKernelBasis ⟨c.size, c.size, ListMatrix.transpose c.size c.fRows⟩).find?
    (c.checkDCContradiction u₀)

/-- A trajectory-level contradiction vector from a basis of the left null space of `[F E]`. -/
def trajectoryWitness (c : Netlist) (u₀ : List ℚ) : Option (List ℚ) :=
  (ratKernelBasis ⟨2 * c.size, c.size,
      ListMatrix.transpose c.size c.fRows ++ ListMatrix.transpose c.size c.eRows⟩).find?
    (c.checkTrajectoryContradiction u₀)

/-- An ambiguity certificate from a solution of `F z = -(G u₀ + b)` and a basis of the null space
of `F`. -/
def ambiguityWitness (c : Netlist) (u₀ : List ℚ) (p : Probe) : Option DCAmbiguityCert :=
  let rhs := (c.dcForcing u₀).map (- ·)
  match (ratSolve ⟨⟨c.size, c.size, c.fRows⟩, rhs⟩).solution,
    (ratKernelBasis ⟨c.size, c.size, c.fRows⟩).find?
      (fun k => (rowsMulVec 1 c.size (c.probeRows [p]) k).headD 0 != 0) with
  | some z, some k => some ⟨z, k⟩
  | _, _ => none

/-- The 1 V and 2 V sources in parallel of `CircuitMNA.lean` (whose declarations are private to
that test module). -/
abbrev clash : Netlist where
  nodes := 1
  inputs := 0
  branches := [⟨1, 0, .voltageSource 1 none⟩, ⟨1, 0, .voltageSource 2 none⟩]

/-- The generated witnesses are accepted: a trajectory-level contradiction for the parallel
sources, an operating-point contradiction but no trajectory-level one for `iCap`, and an
ambiguity certificate for `capFloat`. -/
example : (trajectoryWitness clash []).any (clash.checkTrajectoryContradiction []) = true := by
  decide +kernel
example : (contradictionWitness iCap []).any (iCap.checkDCContradiction []) = true := by
  decide +kernel
example : trajectoryWitness iCap [] = none := by decide +kernel
example : (ambiguityWitness capFloat [] (.voltage 2 0)).any
    (capFloat.checkDCAmbiguity [] (.voltage 2 0)) = true := by decide +kernel

/-- No ambiguity certificate exists for the determined potential of node 1. -/
example : ambiguityWitness capFloat [] (.voltage 1 0) = none := by decide +kernel

/-- The driven source: a contradiction is found at the input `2` but not at `1`, and an ambiguity
certificate at `1` but not at `2`. -/
example : (contradictionWitness driven [2]).any (driven.checkDCContradiction [2]) = true := by
  decide +kernel
example : contradictionWitness driven [1] = none := by decide +kernel
example : (ambiguityWitness driven [1] (.current 0)).any
    (driven.checkDCAmbiguity [1] (.current 0)) = true := by decide +kernel
example : ambiguityWitness driven [2] (.current 0) = none := by decide +kernel

end CslibFrontierTests.CircuitDCCertificate
