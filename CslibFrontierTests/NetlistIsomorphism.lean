/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Electrical.NetlistIsomorphism
import all CslibFrontierTests.StepBandCertificate
import CslibFrontier.Tactic.DecideParse

/-! # Tests for netlist isomorphisms: three identical filter channels as whole netlists

Three copies of the underdamped series RLC low-pass filter of
`CslibFrontierTests.StepBandCertificate` (`R = 100 Ω`, `L = 10 mH`, `C = 1 µF`), each a separate
netlist text driven by its own input port and probed at its capacitor voltage. This is a
whole-netlist example: each channel is parsed on its own, and the isomorphisms relate whole
netlists. Relating channels that are instances inside one board netlist is left under
cslib-community/cslib-frontier#10837. The three texts are written differently: channel A is
`rlcText`; channel B lists its elements in reverse order, numbers its nodes from the output and
writes the values as `1000n`, `0.01` and `100`; channel C lists them in another order and writes
`0.1k`. The isomorphisms `isoB` and `isoC` were found by an untrusted brute-force search over the
node, input and branch bijections; the kernel only checks them (`decide +kernel`).

* **One certificate, two checked isomorphisms, three channels.** The stability and response
  certificate `rlcNetCert` and the step-response band `rlcBand` are checked once, for channel A.
  For channels B and C, every trajectory driven by `1 V` from rest has its capacitor voltage in
  the band, below `1.18 V`, and within `2 %` of `1 V` from `0.9 ms` on (`chanB_step`,
  `chanC_step`), and channel B is exponentially stable with the constants of channel A, through
  the transported guarantee of `rlcNetCert` (`chanB_stable`).
* **Rejections**: a node map that is not a bijection, one that sends a node to the ground, a
  branch map that sends a branch to one of another kind, and the right maps against a channel
  with another resistance or with a reversed capacitor.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.NetlistIsomorphism

open Set Cslib.Electrical Cslib.Electrical.Text
open CslibFrontierTests.StepBandCertificate

/-! ### The channels -/

/-- Channel B: the filter with its elements in reverse order and other value spellings. -/
def chanBText : String := ".title channel B
C2 outB 0 1000n
L2 midB outB 0.01
R2 inB midB 100
V2 inB 0 ac 1
.probe v outB
.end
"

/-- The netlist that `chanBText` describes. -/
abbrev chanB : ParsedNetlist where
  netlist := { nodes := 3, inputs := 1
               branches := [⟨1, 0, .capacitor (1/1000000)⟩, ⟨2, 1, .inductor (1/100)⟩,
                 ⟨3, 2, .resistor 100⟩, ⟨3, 0, .voltageSource 0 (some 0)⟩] }
  probes := [.voltage 1 0]
  nodeNames := ["outB".toList, "midB".toList, "inB".toList]
  branchNames := ["C2".toList, "L2".toList, "R2".toList, "V2".toList]

theorem chanB_parse : parse chanBText = .ok chanB := by decide_parse

/-- Channel C: the filter in a third element order. -/
def chanCText : String := ".title channel C
R31 ch3_in ch3_mid 0.1k
V31 ch3_in 0 dc 0 ac 1
C31 ch3_out 0 1u
L31 ch3_mid ch3_out 10m
.probe v ch3_out 0
.end
"

/-- The netlist that `chanCText` describes. -/
abbrev chanC : ParsedNetlist where
  netlist := { nodes := 3, inputs := 1
               branches := [⟨1, 2, .resistor 100⟩, ⟨1, 0, .voltageSource 0 (some 0)⟩,
                 ⟨3, 0, .capacitor (1/1000000)⟩, ⟨2, 3, .inductor (1/100)⟩] }
  probes := [.voltage 3 0]
  nodeNames := ["ch3_in".toList, "ch3_mid".toList, "ch3_out".toList]
  branchNames := ["R31".toList, "V31".toList, "C31".toList, "L31".toList]

theorem chanC_parse : parse chanCText = .ok chanC := by decide_parse

/-! ### The isomorphisms -/

/-- Channel A onto channel B (from the untrusted search). -/
def isoB : NetlistIso := { nodeMap := [3, 2, 1], inputMap := [0], branchMap := [3, 2, 1, 0] }

/-- Channel A onto channel C (from the untrusted search). -/
def isoC : NetlistIso := { nodeMap := [1, 2, 3], inputMap := [0], branchMap := [1, 0, 3, 2] }

theorem isoB_check : isoB.check rlcParsed.netlist chanB.netlist = true := by decide +kernel

theorem isoC_check : isoC.check rlcParsed.netlist chanC.netlist = true := by decide +kernel

/-- The probes of channels B and C are the renamed probe of channel A. -/
example : chanB.probes = rlcParsed.probes.map (isoB.renameProbe rlcParsed.netlist) ∧
    chanC.probes = rlcParsed.probes.map (isoC.renameProbe rlcParsed.netlist) := by
  decide +kernel

/-! ### Transport of the step-response band -/

/-- The step-response statement of channel A, `rlc_circuit_step`, carried by an accepted
isomorphism onto a channel `c'`: `kOut` is the image of the output node `/out` (node `3`, index
`2`) and `bL` that of the inductor (branch `2`). -/
theorem step_of_iso {σ : NetlistIso} {c' : Netlist} (h : σ.check rlcParsed.netlist c' = true)
    {kOut : Fin c'.nodes} {bL : Fin c'.branches.length} (hk : σ.nodeEquiv h 2 = kOut)
    (hb : σ.branchEquiv h 2 = bL) {φ' : ℝ → Fin c'.nodes → ℝ}
    {i' : ℝ → Fin c'.branches.length → ℝ}
    (hφ' : c'.IsTrajectoryOn (fun _ _ => 1) φ' i' (Ici 0)) (hi₀ : i' 0 bL = 0)
    (hφ₀ : φ' 0 kOut = 0) :
    (∀ t, 0 ≤ t → rlcBand.lo t ≤ φ' t kOut ∧ φ' t kOut ≤ rlcBand.hi t) ∧
      (∀ t, 0 ≤ t → φ' t kOut ≤ 118/100) ∧ ∀ t, 9/10000 ≤ t → |φ' t kOut - 1| ≤ 1/50 := by
  subst hk hb
  exact rlc_circuit_step ((NetlistIso.isTrajectoryOn_iff h).1 hφ') hi₀ hφ₀

/-- **The certified step response of channel B**: for every trajectory driven by `1 V` from rest
(no current in `L2`, `v(outB) = 0`), `v(outB)` lies in the band of channel A on `[0, ∞)`, stays
below `1.18 V` and is within `2 %` of `1 V` from `0.9 ms` on. -/
theorem chanB_step {φ : ℝ → Fin chanB.netlist.nodes → ℝ}
    {i : ℝ → Fin chanB.netlist.branches.length → ℝ}
    (h : chanB.netlist.IsTrajectoryOn (fun _ _ => 1) φ i (Ici 0)) (hi₀ : i 0 1 = 0)
    (hφ₀ : φ 0 0 = 0) :
    (∀ t, 0 ≤ t → rlcBand.lo t ≤ φ t 0 ∧ φ t 0 ≤ rlcBand.hi t) ∧
      (∀ t, 0 ≤ t → φ t 0 ≤ 118/100) ∧ ∀ t, 9/10000 ≤ t → |φ t 0 - 1| ≤ 1/50 :=
  step_of_iso isoB_check
    (Fin.ext (by have := NetlistIso.nodeEquiv_val isoB_check 2; simp_all [isoB]))
    (Fin.ext (by rw [NetlistIso.branchEquiv_val isoB_check]; rfl)) h hi₀ hφ₀

/-- **The certified step response of channel C**, as for channel B, at `v(ch3_out)` with no
current in `L31`. -/
theorem chanC_step {φ : ℝ → Fin chanC.netlist.nodes → ℝ}
    {i : ℝ → Fin chanC.netlist.branches.length → ℝ}
    (h : chanC.netlist.IsTrajectoryOn (fun _ _ => 1) φ i (Ici 0)) (hi₀ : i 0 3 = 0)
    (hφ₀ : φ 0 2 = 0) :
    (∀ t, 0 ≤ t → rlcBand.lo t ≤ φ t 2 ∧ φ t 2 ≤ rlcBand.hi t) ∧
      (∀ t, 0 ≤ t → φ t 2 ≤ 118/100) ∧ ∀ t, 9/10000 ≤ t → |φ t 2 - 1| ≤ 1/50 :=
  step_of_iso isoC_check
    (Fin.ext (by have := NetlistIso.nodeEquiv_val isoC_check 2; simp_all [isoC]))
    (Fin.ext (by rw [NetlistIso.branchEquiv_val isoC_check]; rfl)) h hi₀ hφ₀

/-! ### Transport of the stability and response guarantee -/

/-- **Channel B is exponentially stable**, with the constants of channel A: every trajectory
with zero input converges to `0` exponentially, in the Euclidean norm of all node potentials
and branch currents. No checker runs on channel B. -/
theorem chanB_stable : ∃ M α : ℝ, 0 < α ∧ ∀ φ i, chanB.netlist.IsTrajectoryOn 0 φ i (Ici 0) →
    ∀ t ≥ 0, ‖WithLp.toLp 2 (Fin.append (φ t) (i t))‖ ≤
      M * Real.exp (-(α * t)) * ‖WithLp.toLp 2 (Fin.append (φ 0) (i 0))‖ := by
  obtain ⟨-, -, ⟨M, α, hα, hM⟩, -⟩ :=
    NetlistIso.guarantee (guarantee_of_checkText_of_parse rlcText_parse rlcText_check) isoB_check
  have hz : Cslib.LinearAlgebra.realOfList rlcParsed.netlist.size rlcNetCert.z₀ = 0 := by
    funext j
    fin_cases j <;> simp [Cslib.LinearAlgebra.realOfList, Mathlib.Tactic.Matrix.ofList_apply,
      rlcNetCert, Netlist.size]
  refine ⟨M, α, hα, fun φ i h t ht => ?_⟩
  simpa [hz] using hM φ i h t ht

/-! ### Rejections -/

/-- A node map that is not a bijection is rejected. -/
example : ({ isoB with nodeMap := [3, 3, 1] } : NetlistIso).check rlcParsed.netlist
    chanB.netlist = false := by decide +kernel

/-- A node map sending a node to the ground is rejected. -/
example : ({ isoB with nodeMap := [3, 2, 0] } : NetlistIso).check rlcParsed.netlist
    chanB.netlist = false := by decide +kernel

/-- A branch map sending the inductor to the capacitor is rejected. -/
example : ({ isoB with branchMap := [3, 2, 0, 1] } : NetlistIso).check rlcParsed.netlist
    chanB.netlist = false := by decide +kernel

/-- The maps of `isoB` against a channel B with `R = 200 Ω` are rejected. -/
example : isoB.check rlcParsed.netlist
    { chanB.netlist with branches := chanB.netlist.branches.set 2 ⟨3, 2, .resistor 200⟩ } =
      false := by decide +kernel

/-- The maps of `isoB` against a channel B whose capacitor is written `C2 0 outB` are rejected:
orientation is kept. -/
example : isoB.check rlcParsed.netlist
    { chanB.netlist with branches := chanB.netlist.branches.set 0 ⟨0, 1, .capacitor (1/1000000)⟩ } =
      false := by decide +kernel

end CslibFrontierTests.NetlistIsomorphism
