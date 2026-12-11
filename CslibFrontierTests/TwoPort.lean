/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Electrical.Port
import CslibFrontier.Languages.Electrical.TwoPort

/-! # Tests for ports, Thévenin and Norton equivalents and two-port parameters

The one-ports and the single L-section are computed by `Cslib.Electrical.Netlist.portForm?` or
`Cslib.Electrical.Netlist.classifyOnePort` in the kernel (`decide +kernel`). For the larger
netlists (11 to 16 unknowns), running the generator in the kernel costs several seconds each, so
the tests check the certificates it printed (`Cslib.Electrical.Netlist.portCert`, by `#eval`)
with `Cslib.Electrical.Netlist.checkPortCert` instead. Either way, the soundness theorems of
`CslibFrontier.Languages.Electrical.Port` turn the result into a statement about the DC port
behaviour of the netlist. Values are in ohms, volts and amperes.

* **Divider** (`divider`): a 10 V source and two 1 kΩ resistors. Its output has the Thévenin
  equivalent `v = 5 + 500 i` and hence the Norton equivalent `i = -1/100 + v/500`.
* **Current source** (`isrc`): a 1 A source alone. It has no Thévenin equivalent; the
  classification returns its Norton form `i = 1`.
* **Parallel voltage sources** (`vpar`): 1 V and 2 V in parallel. There is no operating point, so
  the classification reports it, and it has neither a Thévenin nor a Norton equivalent.
* **Loaded cascade** (`stage`, `cascade2`): a 1 kΩ / 1 kΩ L-section has the impedance matrix
  `[[2000, 1000], [1000, 1000]]` and the transmission matrix `[[2, 1000], [1/1000, 1]]`; its
  computed admittance matrix is the inverse of `Z` (`stage_admittance_eq_inv`) and its computed
  hybrid matrix the conversion of `Z`. The
  whole netlist of two such sections, computed by MNA, has the transmission matrix
  `[[5, 3000], [3/1000, 2]]`, which is the product. So its port behaviour is the cascade of the
  stages' (`cascade2_iff_cascade`), and its open-circuit voltage gain is `1/5`
  (`cascade2_gain`), not the `1/4` of the product of the unloaded stage gains.
* **Brune's condition** (`tee`, `teeInv`, `seriesGood`, `seriesBad`): two 1 Ω T sections in
  series. With the second one turned upside down (its common terminal joined to the first one's),
  the port currents stay paired, and the netlist of the connection has `Z = Z₁ + Z₂`
  (`seriesGood_iff_seriesConn`). With both common terminals at the bottom, the series wiring
  shorts the second section's two upper terminals; the netlist then has
  `Z = [[7/2, 5/2], [5/2, 7/2]]`, not `Z₁ + Z₂ = [[4, 2], [2, 4]]`, and its port behaviour is
  not the series connection of the sections' (`seriesBad_ne_seriesConn`).
-/

set_option linter.privateModule false

open Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra Cslib.Electrical
open Cslib.Electrical.TwoPort

namespace Cslib.Electrical.TwoPortTests

/-! ### One-ports -/

/-- A 10 V source at node 1 and a divider of two 1 kΩ resistors; output at node 2. -/
def divider : Netlist :=
  { nodes := 2, inputs := 0,
    branches := [⟨1, 0, .voltageSource 10 none⟩, ⟨1, 2, .resistor 1000⟩,
      ⟨2, 0, .resistor 1000⟩] }

theorem divider_check : divider.check = true := by decide +kernel

theorem divider_classify : divider.classifyOnePort ⟨2, 0⟩ = .thevenin 5 500 := by decide +kernel

/-- **The divider's Thévenin equivalent**: 5 V behind 500 Ω. -/
theorem divider_thevenin (v i : ℝ) : divider.OneDC ⟨2, 0⟩ v i ↔ v = 5 + 500 * i := by
  rw [Netlist.oneDC_iff_of_classify_thevenin divider_check (by decide) divider_classify]
  norm_num

/-- **The divider's Norton equivalent**, from the Thévenin one. -/
theorem divider_norton (v i : ℝ) : divider.OneDC ⟨2, 0⟩ v i ↔ i = -1 / 100 + v / 500 := by
  rw [divider_thevenin]
  constructor <;> intro h <;> linarith

/-- A 1 A current source from node 1 to the ground. -/
def isrc : Netlist := { nodes := 1, inputs := 0, branches := [⟨1, 0, .currentSource 1 none⟩] }

theorem isrc_classify : isrc.classifyOnePort ⟨1, 0⟩ = .norton 1 0 := by decide +kernel

/-- The current source's Norton form: the port current is `1` whatever the voltage. -/
theorem isrc_norton (v i : ℝ) : isrc.OneDC ⟨1, 0⟩ v i ↔ i = 1 := by
  rw [Netlist.oneDC_iff_of_classify_norton (by decide +kernel) (by decide) isrc_classify]
  norm_num

/-- The current source has no Thévenin equivalent. -/
theorem isrc_not_thevenin : ¬ ∃ vth zth : ℝ, ∀ v i, isrc.OneDC ⟨1, 0⟩ v i ↔ v = vth + zth * i := by
  rintro ⟨vth, zth, h⟩
  have := (h (vth + zth * 0) 0).2 rfl
  rw [isrc_norton] at this
  norm_num at this

/-- Two voltage sources, 1 V and 2 V, in parallel between node 1 and the ground. -/
def vpar : Netlist :=
  { nodes := 1, inputs := 0,
    branches := [⟨1, 0, .voltageSource 1 none⟩, ⟨1, 0, .voltageSource 2 none⟩] }

theorem vpar_classify : vpar.classifyOnePort ⟨1, 0⟩ = .noOperatingPoint := by decide +kernel

/-- **Two voltage sources in parallel are reported**: no port voltage and current are compatible
with them, so they have neither a Thévenin nor a Norton equivalent. -/
theorem vpar_no_equivalent :
    (¬ ∃ vth zth : ℝ, ∀ v i, vpar.OneDC ⟨1, 0⟩ v i ↔ v = vth + zth * i) ∧
      ¬ ∃ iN yN : ℝ, ∀ v i, vpar.OneDC ⟨1, 0⟩ v i ↔ i = iN + yN * v := by
  have h := Netlist.not_oneDC_of_classify_noOperatingPoint (by decide +kernel) (by decide)
    vpar_classify
  constructor
  · rintro ⟨vth, zth, he⟩
    exact h _ _ ((he (vth + zth * 0) 0).2 rfl)
  · rintro ⟨iN, yN, he⟩
    exact h _ _ ((he 0 (iN + yN * 0)).2 rfl)

/-! ### A loaded cascade of two dividers -/

private theorem realOfList_zero_two : realOfList 2 [0, 0] = 0 := by
  funext k; fin_cases k <;> simp [ofList_apply]

private theorem impedance_of {c : Netlist} {ports : Fin 2 → Port} {cert : Netlist.PortCert}
    {a b d e : ℚ} (hc : c.check = true) (hp : ∀ k, (ports k).check c = true)
    (hcert : c.checkPortCert ports (fun _ => true) cert = true)
    (hform : c.portCertForm ports (fun _ => true) cert = ⟨[0, 0], [[a, b], [d, e]]⟩) :
    c.DCPortBehavior ports 0 = SatisfiesImpedance !![(a : ℝ), b; d, e] := by
  funext V I
  refine propext ?_
  rw [Netlist.dcPortBehavior_iff_of_checkPortCert hc hp hcert, hform, realOfList_zero_two,
    zero_add]
  have : realOfRows 2 2 [[a, b], [d, e]] = !![(a : ℝ), b; d, e] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ofLists_apply, ofList_apply]
  rw [this]
  rfl

/-- A 1 kΩ / 1 kΩ L-section: series arm from node 1 to node 2, shunt arm from node 2 to the
ground; port 1 at node 1, port 2 at node 2. -/
def stage : Netlist :=
  { nodes := 2, inputs := 0, branches := [⟨1, 2, .resistor 1000⟩, ⟨2, 0, .resistor 1000⟩] }

/-- The ports of `stage`. -/
def stagePorts : Fin 2 → Port := ![⟨1, 0⟩, ⟨2, 0⟩]

theorem stage_portForm :
    stage.portForm? stagePorts (fun _ => true) = some ⟨[0, 0], [[2000, 1000], [1000, 1000]]⟩ := by
  decide +kernel

/-- The impedance matrix of the stage. -/
theorem stage_impedance (V I : Fin 2 → ℝ) :
    stage.DCPortBehavior stagePorts 0 V I ↔ SatisfiesImpedance !![2000, 1000; 1000, 1000] V I := by
  rw [Netlist.dcPortBehavior_iff_impedance (by decide +kernel) (by decide) stage_portForm,
    realOfList_zero_two, zero_add, SatisfiesImpedance]
  have : realOfRows 2 2 [[2000, 1000], [1000, 1000]] = !![2000, 1000; 1000, 1000] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ofLists_apply, ofList_apply]
  rw [this]

/-- The transmission matrix of the stage. -/
theorem stage_abcd (V I : Fin 2 → ℝ) :
    stage.DCPortBehavior stagePorts 0 V I ↔ SatisfiesABCD !![2, 1000; 1 / 1000, 1] V I := by
  rw [stage_impedance, ← satisfiesABCD_abcdOfImpedance_iff (by simp)]
  have : abcdOfImpedance (!![2000, 1000; 1000, 1000] : Matrix (Fin 2) (Fin 2) ℝ) =
      !![2, 1000; 1 / 1000, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [abcdOfImpedance, det_fin_two]
  rw [this]

/-- The admittance parameters of the stage, by MNA with test voltage sources. -/
theorem stage_admittance_portForm :
    stage.portForm? stagePorts (fun _ => false) =
      some ⟨[0, 0], [[1 / 1000, -1 / 1000], [-1 / 1000, 1 / 500]]⟩ := by
  decide +kernel

/-- The admittance matrix of the stage, from its computed admittance parameters. -/
theorem stage_admittance (V I : Fin 2 → ℝ) :
    stage.DCPortBehavior stagePorts 0 V I ↔
      SatisfiesAdmittance !![1 / 1000, -1 / 1000; -1 / 1000, 1 / 500] V I := by
  rw [Netlist.dcPortBehavior_iff_admittance (by decide +kernel) (by decide)
    stage_admittance_portForm, realOfList_zero_two, zero_add, SatisfiesAdmittance]
  have : realOfRows 2 2 [[1 / 1000, -1 / 1000], [-1 / 1000, 1 / 500]] =
      !![1 / 1000, -1 / 1000; -1 / 1000, 1 / 500] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [ofLists_apply, ofList_apply]
  rw [this]

/-- **The computed admittance matrix is the inverse of the computed impedance matrix**: both
describe the stage's port behaviour (`satisfiesAdmittance_inv_iff`, `admittance_ext`). -/
theorem stage_admittance_eq_inv :
    (!![1 / 1000, -1 / 1000; -1 / 1000, 1 / 500] : Matrix (Fin 2) (Fin 2) ℝ) =
      (!![2000, 1000; 1000, 1000])⁻¹ :=
  admittance_ext fun V I => by
    rw [← stage_admittance, satisfiesAdmittance_inv_iff (by
      rw [isUnit_iff_ne_zero, det_fin_two_of]; norm_num), stage_impedance]

/-- The hybrid parameters of the stage, by MNA with a test current source at port 1 and a test
voltage source at port 2. -/
theorem stage_hybrid_portForm :
    stage.portForm? stagePorts ![true, false] = some ⟨[0, 0], [[1000, 1], [-1, 1 / 1000]]⟩ := by
  decide +kernel

/-- The computed hybrid matrix is the conversion of the computed impedance matrix. -/
theorem stage_hybridOfImpedance :
    hybridOfImpedance (!![2000, 1000; 1000, 1000] : Matrix (Fin 2) (Fin 2) ℚ) =
      !![1000, 1; -1, 1 / 1000] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [hybridOfImpedance, det_fin_two]

/-- Two L-sections in cascade, as one netlist: port 1 at node 1, port 2 at node 3. -/
def cascade2 : Netlist :=
  { nodes := 3, inputs := 0,
    branches := [⟨1, 2, .resistor 1000⟩, ⟨2, 0, .resistor 1000⟩, ⟨2, 3, .resistor 1000⟩,
      ⟨3, 0, .resistor 1000⟩] }

/-- The ports of `cascade2`. -/
def cascade2Ports : Fin 2 → Port := ![⟨1, 0⟩, ⟨3, 0⟩]

/-- The certificate for `cascade2` from `Netlist.portCert` (printed by `#eval`, rechecked here). -/
def cascade2Cert : Netlist.PortCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [[5000 / 3, 1000 / 3], [2000 / 3, 1000 / 3], [1000 / 3, 2000 / 3], [1, 0], [0, 1], [1, 0],
      [2 / 3, 1 / 3], [1 / 3, -1 / 3], [1 / 3, 2 / 3], [1, 0], [0, 1]],
    [[-5000 / 3, -2000 / 3, -1000 / 3, 0, 0, 1, 2 / 3, 1 / 3, 1 / 3, -5000 / 3, -1000 / 3],
      [-1000 / 3, -1000 / 3, -2000 / 3, 0, 0, 0, 1 / 3, -1 / 3, 2 / 3, -1000 / 3, -2000 / 3]]⟩

theorem cascade2_checkPortCert :
    cascade2.checkPortCert cascade2Ports (fun _ => true) cascade2Cert = true := by
  decide +kernel

theorem cascade2_portCertForm :
    cascade2.portCertForm cascade2Ports (fun _ => true) cascade2Cert =
      ⟨[0, 0], [[5000 / 3, 1000 / 3], [1000 / 3, 2000 / 3]]⟩ := by
  decide +kernel

/-- The impedance matrix of the whole netlist, by MNA. -/
theorem cascade2_impedance (V I : Fin 2 → ℝ) :
    cascade2.DCPortBehavior cascade2Ports 0 V I ↔
      SatisfiesImpedance !![5000 / 3, 1000 / 3; 1000 / 3, 2000 / 3] V I := by
  rw [impedance_of (by decide +kernel) (by decide) cascade2_checkPortCert
    cascade2_portCertForm]
  norm_num

/-- **The loaded cascade, checked against MNA**: the transmission matrix of the whole netlist is
the product of the stages' matrices, so its port behaviour is the cascade of theirs. -/
theorem cascade2_iff_cascade (V I : Fin 2 → ℝ) :
    cascade2.DCPortBehavior cascade2Ports 0 V I ↔
      cascade (stage.DCPortBehavior stagePorts 0) (stage.DCPortBehavior stagePorts 0) V I := by
  have hs : stage.DCPortBehavior stagePorts 0 = SatisfiesABCD !![2, 1000; 1 / 1000, 1] := by
    funext V I; exact propext (stage_abcd V I)
  have hprod : (!![2, 1000; 1 / 1000, 1] * !![2, 1000; 1 / 1000, 1] :
      Matrix (Fin 2) (Fin 2) ℝ) =
      abcdOfImpedance !![5000 / 3, 1000 / 3; 1000 / 3, 2000 / 3] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [abcdOfImpedance, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hs, ← satisfiesABCD_mul_iff, hprod, satisfiesABCD_abcdOfImpedance_iff (by norm_num),
    cascade2_impedance]

/-- **Loading**: with the output open, the cascade's voltage gain is `1/5`, while each stage
alone has the open-circuit gain `1/2`, whose product `1/4` ignores the loading. -/
theorem cascade2_gain {V I : Fin 2 → ℝ} (h : cascade2.DCPortBehavior cascade2Ports 0 V I)
    (hI : I 1 = 0) : V 1 = V 0 / 5 := by
  rw [cascade2_impedance, SatisfiesImpedance, funext_iff, Fin.forall_fin_two] at h
  simp only [mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
    cons_val_one, empty_val', cons_val_fin_one, hI, mul_zero, add_zero] at h
  rw [h.1, h.2]
  ring

/-- The stage alone, with the output open, has the gain `1/2`. -/
theorem stage_gain {V I : Fin 2 → ℝ} (h : stage.DCPortBehavior stagePorts 0 V I)
    (hI : I 1 = 0) : V 1 = V 0 / 2 := by
  rw [stage_impedance, SatisfiesImpedance, funext_iff, Fin.forall_fin_two] at h
  simp only [mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
    cons_val_one, empty_val', cons_val_fin_one, hI, mul_zero, add_zero] at h
  rw [h.1, h.2]
  ring

/-! ### Series connections and Brune's condition -/

/-- A 1 Ω T section: arms from node 1 and node 2 to the middle node 3, and a 1 Ω leg from node 3
to the ground; ports `(1, 0)` and `(2, 0)`. -/
def tee : Netlist :=
  { nodes := 3, inputs := 0,
    branches := [⟨1, 3, .resistor 1⟩, ⟨3, 2, .resistor 1⟩, ⟨3, 0, .resistor 1⟩] }

/-- The ports of `tee`. -/
def teePorts : Fin 2 → Port := ![⟨1, 0⟩, ⟨2, 0⟩]

/-- The same T section upside down: the leg from the ground to the middle node 1, arms from node
1 to nodes 2 and 3; ports `(0, 2)` and `(0, 3)`, with the common terminal (the ground) positive. -/
def teeInv : Netlist :=
  { nodes := 3, inputs := 0,
    branches := [⟨0, 1, .resistor 1⟩, ⟨1, 2, .resistor 1⟩, ⟨1, 3, .resistor 1⟩] }

/-- The ports of `teeInv`. -/
def teeInvPorts : Fin 2 → Port := ![⟨0, 2⟩, ⟨0, 3⟩]

/-- **Brune's condition holds**: `tee` on top, `teeInv` below, the common terminals joined (at
the ground); composite ports `(1, 5)` and `(2, 6)`. -/
def seriesGood : Netlist :=
  { nodes := 6, inputs := 0,
    branches := [⟨1, 3, .resistor 1⟩, ⟨3, 2, .resistor 1⟩, ⟨3, 0, .resistor 1⟩,
      ⟨0, 4, .resistor 1⟩, ⟨4, 5, .resistor 1⟩, ⟨4, 6, .resistor 1⟩] }

/-- The ports of `seriesGood`. -/
def seriesGoodPorts : Fin 2 → Port := ![⟨1, 5⟩, ⟨2, 6⟩]

/-- **Brune's condition fails**: two `tee`s in series, each with its common terminal at the
bottom. The first section's common terminal (node 4) is joined to both upper terminals of the
second, which shorts them; composite ports `(1, 0)` and `(2, 0)`. -/
def seriesBad : Netlist :=
  { nodes := 5, inputs := 0,
    branches := [⟨1, 3, .resistor 1⟩, ⟨3, 2, .resistor 1⟩, ⟨3, 4, .resistor 1⟩,
      ⟨4, 5, .resistor 1⟩, ⟨5, 4, .resistor 1⟩, ⟨5, 0, .resistor 1⟩] }

/-- The certificate for `tee` from `Netlist.portCert` (printed by `#eval`, rechecked here). -/
def teeCert : Netlist.PortCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [[2, 1], [1, 2], [1, 1], [1, 0], [0, 1], [1, 0], [0, -1], [1, 1], [1, 0], [0, 1]],
    [[-2, -1, -1, 0, 0, 1, 0, 1, -2, -1], [-1, -2, -1, 0, 0, 0, -1, 1, -1, -2]]⟩

theorem tee_checkPortCert :
    tee.checkPortCert teePorts (fun _ => true) teeCert = true := by
  decide +kernel

theorem tee_portCertForm :
    tee.portCertForm teePorts (fun _ => true) teeCert =
      ⟨[0, 0], [[2, 1], [1, 2]]⟩ := by
  decide +kernel

/-- The certificate for `teeInv` from `Netlist.portCert` (printed by `#eval`, rechecked here). -/
def teeInvCert : Netlist.PortCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [[-1, -1], [-2, -1], [-1, -2], [1, 0], [0, 1], [1, 1], [1, 0], [0, 1], [1, 0], [0, 1]],
    [[1, 2, 1, 0, 0, 1, 1, 0, -2, -1], [1, 1, 2, 0, 0, 1, 0, 1, -1, -2]]⟩

theorem teeInv_checkPortCert :
    teeInv.checkPortCert teeInvPorts (fun _ => true) teeInvCert = true := by
  decide +kernel

theorem teeInv_portCertForm :
    teeInv.portCertForm teeInvPorts (fun _ => true) teeInvCert =
      ⟨[0, 0], [[2, 1], [1, 2]]⟩ := by
  decide +kernel

/-- The certificate for `seriesGood` from `Netlist.portCert` (printed by `#eval`, rechecked
here). -/
def seriesGoodCert : Netlist.PortCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [[2, 1], [1, 2], [1, 1], [-1, -1], [-2, -1], [-1, -2], [1, 0], [0, 1], [1, 0], [0, -1],
      [1, 1], [1, 1], [1, 0], [0, 1], [1, 0], [0, 1]],
    [[-2, -1, -1, 1, 2, 1, 0, 0, 1, 0, 1, 1, 1, 0, -4, -2],
      [-1, -2, -1, 1, 1, 2, 0, 0, 0, -1, 1, 1, 0, 1, -2, -4]]⟩

theorem seriesGood_checkPortCert :
    seriesGood.checkPortCert seriesGoodPorts (fun _ => true) seriesGoodCert = true := by
  decide +kernel

theorem seriesGood_portCertForm :
    seriesGood.portCertForm seriesGoodPorts (fun _ => true) seriesGoodCert =
      ⟨[0, 0], [[4, 2], [2, 4]]⟩ := by
  decide +kernel

/-- The certificate for `seriesBad` from `Netlist.portCert` (printed by `#eval`, rechecked here). -/
def seriesBadCert : Netlist.PortCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [[7 / 2, 5 / 2], [5 / 2, 7 / 2], [5 / 2, 5 / 2], [3 / 2, 3 / 2], [1, 1], [1, 0], [0, 1], [1, 0],
      [0, -1], [1, 1], [1 / 2, 1 / 2], [-1 / 2, -1 / 2], [1, 1], [1, 0], [0, 1]],
    [[-7 / 2, -5 / 2, -5 / 2, -3 / 2, -1, 0, 0, 1, 0, 1, 1 / 2, -1 / 2, 1, -7 / 2, -5 / 2],
      [-5 / 2, -7 / 2, -5 / 2, -3 / 2, -1, 0, 0, 0, -1, 1, 1 / 2, -1 / 2, 1, -5 / 2, -7 / 2]]⟩

theorem seriesBad_checkPortCert :
    seriesBad.checkPortCert teePorts (fun _ => true) seriesBadCert = true := by
  decide +kernel

theorem seriesBad_portCertForm :
    seriesBad.portCertForm teePorts (fun _ => true) seriesBadCert =
      ⟨[0, 0], [[7 / 2, 5 / 2], [5 / 2, 7 / 2]]⟩ := by
  decide +kernel


/-- With Brune's condition, the series wiring of the netlists is the series connection of their
port behaviours: `Z = Z₁ + Z₂`. -/
theorem seriesGood_iff_seriesConn (V I : Fin 2 → ℝ) :
    seriesGood.DCPortBehavior seriesGoodPorts 0 V I ↔
      seriesConn (tee.DCPortBehavior teePorts 0) (teeInv.DCPortBehavior teeInvPorts 0) V I := by
  rw [impedance_of (by decide +kernel) (by decide) seriesGood_checkPortCert
      seriesGood_portCertForm,
    impedance_of (by decide +kernel) (by decide) tee_checkPortCert
      tee_portCertForm,
    impedance_of (by decide +kernel) (by decide) teeInv_checkPortCert
      teeInv_portCertForm,
    seriesConn_satisfiesImpedance_iff]
  have : (!![((4 : ℚ) : ℝ), (2 : ℚ); (2 : ℚ), (4 : ℚ)] : Matrix (Fin 2) (Fin 2) ℝ) =
      !![((2 : ℚ) : ℝ), (1 : ℚ); (1 : ℚ), (2 : ℚ)] +
        !![((2 : ℚ) : ℝ), (1 : ℚ); (1 : ℚ), (2 : ℚ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  rw [this]

/-- **Without Brune's condition the naive sum is wrong**: the port behaviour of the series wiring
of two `tee`s is not the series connection of their port behaviours (`Z₁ + Z₂ = [[4, 2], [2, 4]]`,
while the netlist has `[[7/2, 5/2], [5/2, 7/2]]`). -/
theorem seriesBad_ne_seriesConn :
    ¬ ∀ V I, seriesBad.DCPortBehavior teePorts 0 V I ↔
      seriesConn (tee.DCPortBehavior teePorts 0) (tee.DCPortBehavior teePorts 0) V I := by
  intro h
  rw [impedance_of (by decide +kernel) (by decide) seriesBad_checkPortCert
      seriesBad_portCertForm,
    impedance_of (by decide +kernel) (by decide) tee_checkPortCert
      tee_portCertForm] at h
  simp only [seriesConn_satisfiesImpedance_iff] at h
  have := congrFun (congrFun (impedance_ext h) 0) 0
  norm_num at this

/-! ### The port predicates unfold outside their modules -/

/-- `Netlist.OneDC` unfolds to the DC port behaviour of the one-port. -/
theorem oneDC_unfold (c : Netlist) (p : Port) (v i : ℝ) :
    c.OneDC p v i ↔ c.DCPortBehavior ![p] 0 ![v] ![i] :=
  Iff.rfl

/-- `Netlist.DCPortBehavior` unfolds to an operating point of the netlist with its ports
driven. -/
theorem dcPortBehavior_unfold (c : Netlist) {n : ℕ} (ports : Fin n → Port)
    (u : Fin c.inputs → ℝ) (V I : Fin n → ℝ) :
    c.DCPortBehavior ports u V I ↔ ∃ φ i, (c.withPorts ports).IsOperatingPoint u φ i ∧ ∀ k,
      V k = potential φ (ports k).pos - potential φ (ports k).neg ∧
        I k = potential φ (c.portNode k) :=
  Iff.rfl

/-- `Netlist.IsOperatingPoint` unfolds to a constant trajectory. -/
theorem isOperatingPoint_unfold (c : Netlist) (u : Fin c.inputs → ℝ) (φ : Fin c.nodes → ℝ)
    (i : Fin c.branches.length → ℝ) :
    c.IsOperatingPoint u φ i ↔ c.IsTrajectoryOn (fun _ => u) (fun _ => φ) (fun _ => i) Set.univ :=
  Iff.rfl

/-- `seriesConn` and `parallelConn` unfold outside their module. -/
theorem seriesConn_parallelConn_unfold (P Q : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop)
    (V I : Fin 2 → ℝ) :
    (seriesConn P Q V I ↔ ∃ V₁ V₂, P V₁ I ∧ Q V₂ I ∧ V = V₁ + V₂) ∧
      (parallelConn P Q V I ↔ ∃ I₁ I₂, P V I₁ ∧ Q V I₂ ∧ I = I₁ + I₂) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- `TwoPort.SatisfiesHybrid` unfolds outside its module. -/
theorem satisfiesHybrid_unfold (H : Matrix (Fin 2) (Fin 2) ℝ) (V I : Fin 2 → ℝ) :
    SatisfiesHybrid H V I ↔ ![V 0, I 1] = H *ᵥ ![I 0, V 1] :=
  Iff.rfl

end Cslib.Electrical.TwoPortTests
