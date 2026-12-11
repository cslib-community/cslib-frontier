/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import all CslibFrontierTests.TwoPort
import CslibFrontier.Languages.Electrical.PortWiring

/-! # Tests for wiring netlists at ports

The netlists of `CslibFrontierTests.TwoPort` are split into parts by checked decompositions
(`Cslib.Electrical.Text.Decomposition.check`, evaluated by the kernel), and the theorems of
`CslibFrontier.Languages.Electrical.PortWiring` give their port behaviours from the parts'.
Values are in ohms, siemens, volts and amperes.

* **Loaded cascade** (`cascade2_eq_cascade`): the two L-sections of `cascade2`, referenced to
  the ground and joined at node 2. The whole netlist's port behaviour is the cascade of the
  stages', from the structure of the wiring alone, so its transmission matrix is the product of
  theirs (`cascade2_abcd`) without solving the whole netlist (which
  `CslibFrontierTests.TwoPort.cascade2_iff_cascade` does by MNA).
* **Series wiring, valid** (`seriesGood_eq_seriesConn`): the upright and the inverted T sections
  of `seriesGood`, common terminals at the ground; `Z = Z₁ + Z₂` (`seriesGood_impedance`).
* **Series wiring, invalid** (`seriesBad_not_paired`): `seriesBad` with the junctions as
  zero-volt jumpers, so that it splits into the upper section with its jumpers (`teeJ`, a
  four-terminal part) and the lower section. The wiring is a series wiring, and its impedance
  matrix is not `Z₁ + Z₂`, so by the series inclusion
  (`Decomposition.dcPortBehavior_le_seriesConn_of_paired`) a current circulates.
* **Horrocks and Nightingale's pair** (1976, Fig. 3, p. 84; `hnI`, `hnII`, with their reference
  terminal 4 as the ground): the parallel connection has `Y = Y_I + Y_II`
  (`hnPair_admittance`), the matrices of the paper, but a current circulates through `N_I` at
  the operating point with port voltages `(0, 2)` (`hn_not_paired`), so no certificate passes the
  direct check.
* **The direct check** (`hnScaled_checkPaired`): `N_I` in parallel with a copy with every
  conductance and the transconductance doubled. The check accepts the generated multipliers, so
  the port currents stay paired, and any admittance matrix of the connection is `Y_I + Y_2I`
  (`hnScaled_admittance`), found without solving the connection. The generator
  `Decomposition.pairedCert` reproduces the certificate (`hnScaled_pairedCert`).
* **Parallel wiring** (`stageParallel_eq_parallelConn`): two copies of the stage of `cascade2`
  wired terminal to terminal, referenced to the ground: the port behaviour is the parallel
  connection of the stages'.
-/

set_option linter.privateModule false

open Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra Cslib.Electrical Cslib.Electrical.Text
open Cslib.Electrical.TwoPort
open Cslib.Electrical.TwoPortTests

namespace CslibFrontierTests.PortWiring

/-- Node or branch names `n0, n1, …`, for netlists written directly. -/
def names (k : ℕ) : List (List Char) := (List.range k).map fun j => "n".toList ++ Nat.toDigits 10 j

/-- The input of a netlist without inputs. -/
private theorem inputs_zero {k : ℕ} (hk : k = 0) (a b : Fin k → ℝ) : a = b := by
  subst hk; exact Subsingleton.elim _ _

/-- The DC port behaviour of a netlist without inputs does not depend on the (empty) input. -/
private theorem dc_inputs_zero {c : Netlist} (hc : c.inputs = 0) {n : ℕ} {ports : Fin n → Port}
    {u : Fin c.inputs → ℝ} : c.DCPortBehavior ports u = c.DCPortBehavior ports 0 := by
  rw [inputs_zero hc u 0]

/-- A sum over the branches of a netlist written out, as a sum over `Fin n`. -/
private theorem sum_len {l : List Branch} {n : ℕ} (h : l.length = n) (f : Fin l.length → ℝ) :
    ∑ b, f b = ∑ b : Fin n, f (Fin.cast h.symm b) := by
  subst h
  rfl

/-! ### A loaded cascade of two dividers -/

/-- `cascade2` of `CslibFrontierTests.TwoPort`, as a parsed netlist. -/
def cascadeN : ParsedNetlist := ⟨cascade2, [], names 3, names 4⟩

/-- `cascade2` split into its two L-sections, joined at node 2. -/
def cascadeDec : Decomposition where
  parts := [⟨⟨stage, [1, 2], [1, 2], []⟩, [0, 1]⟩, ⟨⟨stage, [1, 2], [2, 3], []⟩, [2, 3]⟩]
  probes := []

theorem cascadeDec_check : cascadeDec.check cascadeN = true := by decide +kernel

/-- **The loaded cascade, from the wiring**: the port behaviour of the whole netlist is the cascade
of the stages', by the structure of the wiring alone (no MNA of the whole netlist). -/
theorem cascade2_eq_cascade :
    cascade2.DCPortBehavior cascade2Ports 0 =
      cascade (stage.DCPortBehavior stagePorts 0) (stage.DCPortBehavior stagePorts 0) := by
  have := Decomposition.dcPortBehavior_eq_cascade (N := cascadeN) (D := cascadeDec)
    cascadeDec_check (p := ⟨0, by decide⟩) (q := ⟨1, by decide⟩)
    (by decide) (by decide) (ports := fun _ => stagePorts) (by decide +kernel)
    (x₁ := 1) (x₂ := 2) (x₃ := 3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl) 0
  rw [show cascade2.DCPortBehavior cascade2Ports 0 =
    cascadeN.netlist.DCPortBehavior ![⟨1, 0⟩, ⟨3, 0⟩] 0 from rfl, this]
  congr 1

/-- With the stages' transmission matrices (`stage_abcd`), the whole netlist's transmission
matrix is their product, without solving the whole netlist. -/
theorem cascade2_abcd (V I : Fin 2 → ℝ) :
    cascade2.DCPortBehavior cascade2Ports 0 V I ↔
      SatisfiesABCD (!![2, 1000; 1 / 1000, 1] * !![2, 1000; 1 / 1000, 1]) V I := by
  have hs : stage.DCPortBehavior stagePorts 0 = SatisfiesABCD !![2, 1000; 1 / 1000, 1] := by
    funext V I; exact propext (stage_abcd V I)
  rw [cascade2_eq_cascade, hs, satisfiesABCD_mul_iff]

/-! ### Two dividers in parallel -/

/-- Two copies of `stage`, wired terminal to terminal. -/
def stageParallel : Netlist :=
  { nodes := 2, inputs := 0, branches := stage.branches ++ stage.branches }

/-- `stageParallel` as a parsed netlist. -/
def stageParallelN : ParsedNetlist := ⟨stageParallel, [], names 2, names 4⟩

/-- `stageParallel` split into its two copies of `stage`. -/
def stageParallelDec : Decomposition where
  parts := [⟨⟨stage, [1, 2], [1, 2], []⟩, [0, 1]⟩, ⟨⟨stage, [1, 2], [1, 2], []⟩, [2, 3]⟩]
  probes := []

theorem stageParallelDec_check : stageParallelDec.check stageParallelN = true := by
  decide +kernel

/-- **Two dividers in parallel, from the wiring**: the port behaviour is the parallel connection
of the stages' (`Decomposition.dcPortBehavior_eq_parallelConn`). -/
theorem stageParallel_eq_parallelConn :
    stageParallel.DCPortBehavior stagePorts 0 =
      parallelConn (stage.DCPortBehavior stagePorts 0) (stage.DCPortBehavior stagePorts 0) := by
  have := Decomposition.dcPortBehavior_eq_parallelConn (N := stageParallelN)
    (D := stageParallelDec) stageParallelDec_check (p := ⟨0, by decide⟩) (q := ⟨1, by decide⟩)
    (by decide) (by decide) (ports := fun _ => stagePorts) (by decide +kernel)
    (x₁ := 1) (x₂ := 2) (by decide) (by decide) (by decide)
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl) 0
  rw [show stageParallel.DCPortBehavior stagePorts 0 =
    stageParallelN.netlist.DCPortBehavior ![⟨1, 0⟩, ⟨2, 0⟩] 0 from rfl, this]
  congr 1

/-! ### Two T sections in series, Brune's condition holding -/

/-- `seriesGood` of `CslibFrontierTests.TwoPort`, as a parsed netlist. -/
def seriesGoodN : ParsedNetlist := ⟨seriesGood, [], names 6, names 6⟩

/-- `seriesGood` split into the upright section (nodes 1–3) and the inverted one (nodes 4–6),
whose common terminals meet at the ground. -/
def seriesGoodDec : Decomposition where
  parts := [⟨⟨tee, [1, 2], [1, 2, 3], []⟩, [0, 1, 2]⟩, ⟨⟨teeInv, [2, 3], [4, 5, 6], []⟩, [3, 4, 5]⟩]
  probes := []

theorem seriesGoodDec_check : seriesGoodDec.check seriesGoodN = true := by decide +kernel

/-- The ports of the two sections. -/
def seriesGoodParts (r : Fin seriesGoodDec.parts.length) : Fin 2 → Port :=
  if (r : ℕ) = 0 then teePorts else teeInvPorts

/-- **The series wiring with the common terminals joined is the series connection** of the
sections' port behaviours, from the structure of the wiring alone. -/
theorem seriesGood_eq_seriesConn :
    seriesGood.DCPortBehavior seriesGoodPorts 0 =
      seriesConn (tee.DCPortBehavior teePorts 0) (teeInv.DCPortBehavior teeInvPorts 0) := by
  have := Decomposition.dcPortBehavior_eq_seriesConn (N := seriesGoodN) (D := seriesGoodDec)
    seriesGoodDec_check (p := ⟨0, by decide⟩) (q := ⟨1, by decide⟩)
    (by decide) (by decide) (ports := seriesGoodParts) (by decide +kernel)
    (x₁ := 1) (x₂ := 2) (y₁ := 5) (y₂ := 6) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl) 0
  rw [show seriesGood.DCPortBehavior seriesGoodPorts 0 =
    seriesGoodN.netlist.DCPortBehavior ![⟨1, 5⟩, ⟨2, 6⟩] 0 from rfl, this]
  congr 1

/-- With the sections' impedance matrices, `Z = Z₁ + Z₂` for the whole netlist, without solving
it. -/
theorem seriesGood_impedance (V I : Fin 2 → ℝ) :
    seriesGood.DCPortBehavior seriesGoodPorts 0 V I ↔
      SatisfiesImpedance (!![2, 1; 1, 2] + !![2, 1; 1, 2]) V I := by
  rw [seriesGood_eq_seriesConn,
    impedance_of (by decide +kernel) (by decide) tee_checkPortCert tee_portCertForm,
    impedance_of (by decide +kernel) (by decide) teeInv_checkPortCert teeInv_portCertForm,
    seriesConn_satisfiesImpedance_iff]
  norm_num

/-! ### Horrocks and Nightingale's pair -/

/-- Horrocks and Nightingale's network `N_I` (1976, Fig. 3, p. 84), with their terminal 4 as the
ground: 1 S between terminals 1 and 2 and between 3 and 4, and a current `V₂₄` from terminal 1 to
4 controlled by the voltage of terminal 2. -/
def hnI : Netlist :=
  { nodes := 3, inputs := 0,
    branches := [⟨1, 2, .resistor 1⟩, ⟨3, 0, .resistor 1⟩, ⟨1, 0, .vccs 1 2 0⟩] }

/-- Horrocks and Nightingale's network `N_II`: 1 S between terminals 1 and 2 and between 3 and 4. -/
def hnII : Netlist :=
  { nodes := 3, inputs := 0, branches := [⟨1, 2, .resistor 1⟩, ⟨3, 0, .resistor 1⟩] }

/-- The ports of both networks and of their connection: `(1, 3)` and `(2, 4)`. -/
def hnPorts : Fin 2 → Port := ![⟨1, 3⟩, ⟨2, 0⟩]

/-- `N_I` and `N_II` in parallel, terminal to terminal. -/
def hnPair : Netlist := { nodes := 3, inputs := 0, branches := hnI.branches ++ hnII.branches }

/-- `hnPair` as a parsed netlist. -/
def hnN : ParsedNetlist := ⟨hnPair, [], names 3, names 5⟩

/-- `hnPair` split into `N_I` and `N_II`; every node is a terminal of both. -/
def hnDec : Decomposition where
  parts := [⟨⟨hnI, [1, 2, 3], [1, 2, 3], []⟩, [0, 1, 2]⟩,
    ⟨⟨hnII, [1, 2, 3], [1, 2, 3], []⟩, [3, 4]⟩]
  probes := []

theorem hnDec_check : hnDec.check hnN = true := by decide +kernel

private theorem admittance_of {c : Netlist} {ports : Fin 2 → Port} {a b d e : ℚ}
    (hc : c.check = true) (hp : ∀ k, (ports k).check c = true)
    (h : c.portForm? ports (fun _ => false) = some ⟨[0, 0], [[a, b], [d, e]]⟩) (V I : Fin 2 → ℝ) :
    c.DCPortBehavior ports 0 V I ↔ SatisfiesAdmittance !![(a : ℝ), b; d, e] V I := by
  rw [Netlist.dcPortBehavior_iff_admittance hc hp h, realOfList_zero_two, zero_add]
  have : realOfRows 2 2 [[a, b], [d, e]] = !![(a : ℝ), b; d, e] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ofLists_apply, ofList_apply]
  rw [this]
  rfl

theorem hnI_portForm :
    hnI.portForm? hnPorts (fun _ => false) = some ⟨[0, 0], [[1 / 2, 0], [-1 / 2, 1]]⟩ := by
  decide +kernel

theorem hnII_portForm :
    hnII.portForm? hnPorts (fun _ => false) =
      some ⟨[0, 0], [[1 / 2, -1 / 2], [-1 / 2, 1 / 2]]⟩ := by
  decide +kernel

theorem hnPair_portForm :
    hnPair.portForm? hnPorts (fun _ => false) = some ⟨[0, 0], [[1, -1 / 2], [-1, 3 / 2]]⟩ := by
  decide +kernel

/-- **Horrocks and Nightingale's pair is compatible**: the admittance matrix of the connection is
the sum `Y_I + Y_II` (1976, p. 84). -/
theorem hnPair_admittance (V I : Fin 2 → ℝ) :
    hnPair.DCPortBehavior hnPorts 0 V I ↔
      parallelConn (hnI.DCPortBehavior hnPorts 0) (hnII.DCPortBehavior hnPorts 0) V I := by
  have hI : hnI.DCPortBehavior hnPorts 0 = SatisfiesAdmittance !![((1 / 2 : ℚ) : ℝ), (0 : ℚ);
      (-1 / 2 : ℚ), (1 : ℚ)] := by
    funext V I; exact propext (admittance_of (by decide +kernel) (by decide) hnI_portForm V I)
  have hII : hnII.DCPortBehavior hnPorts 0 = SatisfiesAdmittance !![((1 / 2 : ℚ) : ℝ),
      (-1 / 2 : ℚ); (-1 / 2 : ℚ), (1 / 2 : ℚ)] := by
    funext V I; exact propext (admittance_of (by decide +kernel) (by decide) hnII_portForm V I)
  rw [hI, hII, parallelConn_satisfiesAdmittance_iff,
    admittance_of (by decide +kernel) (by decide) hnPair_portForm]
  have : (!![((1 : ℚ) : ℝ), (-1 / 2 : ℚ); (-1 : ℚ), (3 / 2 : ℚ)] : Matrix (Fin 2) (Fin 2) ℝ) =
      !![((1 / 2 : ℚ) : ℝ), (0 : ℚ); (-1 / 2 : ℚ), (1 : ℚ)] +
        !![((1 / 2 : ℚ) : ℝ), (-1 / 2 : ℚ); (-1 / 2 : ℚ), (1 / 2 : ℚ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  rw [this]

/-- An operating point of the pair with the port voltages `(0, 2)`: the node potentials, the
branch currents and the port currents `(-1, 3)`. -/
theorem hnPair_operatingPoint :
    hnPair.IsPortOperatingPoint hnPorts 0 ![1 / 2, 2, 1 / 2] ![-3 / 2, 1 / 2, 2, -3 / 2, 1 / 2]
      ![-1, 3] := by
  refine ⟨fun t b => ?_, fun k => ?_⟩
  · fin_cases b <;>
      simp [hnPair, hnI, hnII, Element.Law, potential] <;> norm_num
  · simp only [Netlist.terminalCurrent]
    rw [sum_len (n := 5) rfl]
    fin_cases k <;>
      simp [hnPair, hnI, hnII, hnPorts, Fin.sum_univ_five, Branch.incidence, Port.injection,
        Port.incidence] <;> norm_num

/-- **A circulating current flows in Horrocks and Nightingale's pair**: at the operating point
`hnPair_operatingPoint`, the currents entering `N_I` at terminals 1 and 3 do not cancel, so the
port currents of `N_I` are not paired, although the admittances add (`hnPair_admittance`).
Brune's condition is sufficient for the sum rule, not necessary. -/
theorem hn_not_paired :
    ¬ Decomposition.Paired (m := fun _ => 2) hnN hnDec (fun _ => hnPorts) hnPorts 0 := by
  intro hp
  obtain ⟨J, hJ⟩ := hp _ _ _ hnPair_operatingPoint ⟨0, by decide⟩
  have h1 := hJ ⟨0, by decide⟩
  have h3 := hJ ⟨2, by decide⟩
  simp only [Netlist.terminalCurrent] at h1 h3
  rw [sum_len (n := 3) rfl] at h1 h3
  simp [hnN, hnPair, hnII, hnDec, hnI, hnPorts, Fin.sum_univ_three, Branch.incidence,
    Port.injection, Port.incidence, Decomposition.restrictCur, Decomposition.part] at h1 h3
  linarith

/-! ### Two T sections in series, Brune's condition failing -/

/-- The upper T section of `seriesBad` with its common terminal (node 4) wired to two terminals
5 and 6 by zero-volt jumpers: a four-terminal part with the ports `(1, 5)` and `(2, 6)`. -/
def teeJ : Netlist :=
  { nodes := 6, inputs := 0,
    branches := [⟨1, 3, .resistor 1⟩, ⟨3, 2, .resistor 1⟩, ⟨3, 4, .resistor 1⟩,
      ⟨4, 5, .voltageSource 0 none⟩, ⟨4, 6, .voltageSource 0 none⟩] }

/-- The ports of `teeJ`. -/
def teeJPorts : Fin 2 → Port := ![⟨1, 5⟩, ⟨2, 6⟩]

/-- `seriesBad` with the jumpers made explicit: `teeJ`, and a `tee` on the nodes 5, 6, 7 with its
common terminal at the ground; ports `(1, 0)` and `(2, 0)`. It is the netlist of `seriesBad` with
the second section's upper terminals joined through the jumpers instead of shorted. -/
def seriesBadJ : Netlist :=
  { nodes := 7, inputs := 0,
    branches := teeJ.branches ++ [⟨5, 7, .resistor 1⟩, ⟨7, 6, .resistor 1⟩, ⟨7, 0, .resistor 1⟩] }

/-- `seriesBadJ` as a parsed netlist. -/
def seriesBadN : ParsedNetlist := ⟨seriesBadJ, [], names 7, names 8⟩

/-- `seriesBadJ` split into `teeJ` and the lower `tee`. -/
def seriesBadDec : Decomposition where
  parts := [⟨⟨teeJ, [1, 2, 5, 6], [1, 2, 3, 4, 5, 6], []⟩, [0, 1, 2, 3, 4]⟩,
    ⟨⟨tee, [1, 2], [5, 6, 7], []⟩, [5, 6, 7]⟩]
  probes := []

theorem seriesBadDec_check : seriesBadDec.check seriesBadN = true := by decide +kernel

/-- The ports of the two parts. -/
def seriesBadParts (r : Fin seriesBadDec.parts.length) : Fin 2 → Port :=
  if (r : ℕ) = 0 then teeJPorts else teePorts

/-- The certificate for `teeJ` from `Netlist.portCert` (printed by `#eval`, rechecked here). -/
def teeJCert : Netlist.PortCert :=
  ⟨List.replicate 15 0,
    [[2, 1], [1, 2], [1, 1], [0, 0], [0, 0], [0, 0], [1, 0], [0, 1], [1, 0], [0, -1], [1, 1],
      [1, 0], [0, 1], [1, 0], [0, 1]],
    [[-2, -1, -1, 0, 0, 0, 0, 0, 1, 0, 1, -1, 0, -2, -1],
      [-1, -2, -1, 0, 0, 0, 0, 0, 0, -1, 1, 0, -1, -1, -2]]⟩

theorem teeJ_checkPortCert : teeJ.checkPortCert teeJPorts (fun _ => true) teeJCert = true := by
  decide +kernel

theorem teeJ_portCertForm :
    teeJ.portCertForm teeJPorts (fun _ => true) teeJCert = ⟨[0, 0], [[2, 1], [1, 2]]⟩ := by
  decide +kernel

/-- The certificate for `seriesBadJ` from `Netlist.portCert` (printed by `#eval`, rechecked
here). -/
def seriesBadJCert : Netlist.PortCert :=
  ⟨List.replicate 19 0,
    [[7 / 2, 5 / 2], [5 / 2, 7 / 2], [5 / 2, 5 / 2], [3 / 2, 3 / 2], [3 / 2, 3 / 2], [3 / 2, 3 / 2],
      [1, 1], [1, 0], [0, 1], [1, 0], [0, -1], [1, 1], [1 / 2, 1 / 2], [1 / 2, 1 / 2],
      [1 / 2, 1 / 2], [-1 / 2, -1 / 2], [1, 1], [1, 0], [0, 1]],
    [[-7 / 2, -5 / 2, -5 / 2, -3 / 2, -3 / 2, -3 / 2, -1, 0, 0, 1, 0, 1, -1 / 2, -1 / 2, 1 / 2,
        -1 / 2, 1, -7 / 2, -5 / 2],
      [-5 / 2, -7 / 2, -5 / 2, -3 / 2, -3 / 2, -3 / 2, -1, 0, 0, 0, -1, 1, -1 / 2, -1 / 2, 1 / 2,
        -1 / 2, 1, -5 / 2, -7 / 2]]⟩

theorem seriesBadJ_checkPortCert :
    seriesBadJ.checkPortCert teePorts (fun _ => true) seriesBadJCert = true := by
  decide +kernel

theorem seriesBadJ_portCertForm :
    seriesBadJ.portCertForm teePorts (fun _ => true) seriesBadJCert =
      ⟨[0, 0], [[7 / 2, 5 / 2], [5 / 2, 7 / 2]]⟩ := by
  decide +kernel

/-- **A circulating current flows in the bad series wiring.** The wiring of `teeJ` (port `j` from
`x j` to `z j`) and the lower `tee` (from `z j` to the ground) is a series wiring, so if it kept
the port currents paired, the impedance matrix of the whole would be `Z₁ + Z₂ = [[4, 2], [2, 4]]`
(`dcPortBehavior_le_seriesConn_of_paired`, `impedance_eq_add_of_le`); it is
`[[7/2, 5/2], [5/2, 7/2]]`. -/
theorem seriesBad_not_paired :
    ¬ Decomposition.Paired (m := fun _ => 2) seriesBadN seriesBadDec seriesBadParts
      (fun j => ⟨![1, 2] j, ![0, 0] j⟩) 0 := by
  intro hp
  have hle := Decomposition.dcPortBehavior_le_seriesConn_of_paired (N := seriesBadN)
    (D := seriesBadDec) seriesBadDec_check (p := ⟨0, by decide⟩)
    (q := ⟨1, by decide⟩) (by decide) (by decide) (ports := seriesBadParts) (by decide +kernel)
    (x := ![1, 2]) (y := ![0, 0]) (z := ![5, 6]) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl) hp
  have hG : (fun j : Fin 2 => (⟨![1, 2] j, ![0, 0] j⟩ : Port)) = teePorts := by
    funext j; fin_cases j <;> rfl
  rw [hG] at hle
  have hZ := impedance_eq_add_of_le
    (R := seriesBadJ.DCPortBehavior teePorts 0) (P := teeJ.DCPortBehavior teeJPorts 0)
    (Q := tee.DCPortBehavior teePorts 0)
    (fun V I => Iff.of_eq (congrFun (congrFun (impedance_of (by decide +kernel) (by decide)
      seriesBadJ_checkPortCert seriesBadJ_portCertForm) V) I))
    (fun V I => Iff.of_eq (congrFun (congrFun (impedance_of (by decide +kernel) (by decide)
      teeJ_checkPortCert teeJ_portCertForm) V) I))
    (fun V I => Iff.of_eq (congrFun (congrFun (impedance_of (by decide +kernel) (by decide)
      tee_checkPortCert tee_portCertForm) V) I))
    (fun V I hVI => by
      rw [dc_inputs_zero rfl, dc_inputs_zero rfl] at *
      exact hle V I hVI)
  have := congrFun (congrFun hZ 0) 0
  norm_num at this

/-! ### The direct check: Horrocks and Nightingale's `N_I` with a scaled copy -/

/-- `N_I` with every conductance and the transconductance doubled. -/
def hn2I : Netlist :=
  { nodes := 3, inputs := 0,
    branches := [⟨1, 2, .resistor (1 / 2)⟩, ⟨3, 0, .resistor (1 / 2)⟩, ⟨1, 0, .vccs 2 2 0⟩] }

/-- `N_I` and `2 N_I` in parallel, terminal to terminal. -/
def hnScaled : Netlist :=
  { nodes := 3, inputs := 0, branches := hnI.branches ++ hn2I.branches }

/-- `hnScaled` as a parsed netlist. -/
def hnScaledN : ParsedNetlist := ⟨hnScaled, [], names 3, names 6⟩

/-- `hnScaled` split into `N_I` and `2 N_I`. -/
def hnScaledDec : Decomposition where
  parts := [⟨⟨hnI, [1, 2, 3], [1, 2, 3], []⟩, [0, 1, 2]⟩,
    ⟨⟨hn2I, [1, 2, 3], [1, 2, 3], []⟩, [3, 4, 5]⟩]
  probes := []

theorem hnScaledDec_check : hnScaledDec.check hnScaledN = true := by decide +kernel

/-- The multipliers from `Decomposition.pairedCert` (printed by `#eval`, rechecked here): one row
per part and local node, zero where the circulating current is zero by definition. -/
def hnScaledCert : List (List (List ℚ)) :=
  [[List.replicate 13 0, List.replicate 13 0,
      [-1 / 3, 0, -1 / 3, 0, 0, -2 / 3, -2 / 3, -2 / 3, 2 / 3, 2 / 3, 1 / 3, 0, 0]],
    [List.replicate 13 0, List.replicate 13 0,
      [-2 / 3, 0, -2 / 3, 0, 0, 2 / 3, 2 / 3, 2 / 3, -2 / 3, -2 / 3, -1 / 3, 0, 0]]]

/-- **The direct check passes**: no current circulates between `N_I` and `2 N_I` at any DC
operating point of their parallel connection. -/
theorem hnScaled_checkPaired :
    Decomposition.checkPaired hnScaledN hnScaledDec (m := fun _ => 2) (fun _ => hnPorts) hnPorts
      hnScaledCert = true := by
  decide +kernel

/-- The generator `Decomposition.pairedCert` reproduces `hnScaledCert`. -/
theorem hnScaled_pairedCert :
    Decomposition.pairedCert hnScaledN hnScaledDec (m := fun _ => 2) (fun _ => hnPorts) hnPorts =
      hnScaledCert := by
  decide +kernel

theorem hn2I_portForm :
    hn2I.portForm? hnPorts (fun _ => false) = some ⟨[0, 0], [[1, 0], [-1, 2]]⟩ := by
  decide +kernel

/-- **Admittances add, from the direct check**: the parallel inclusion
(`Decomposition.dcPortBehavior_le_parallelConn_of_paired`) with the certified pairing gives
`Y = Y_I + Y_2I` for any admittance matrix `Y` of the connection, without solving the
connection. -/
theorem hnScaled_admittance {Y : Matrix (Fin 2) (Fin 2) ℝ}
    (hY : ∀ V I, hnScaled.DCPortBehavior hnPorts 0 V I ↔ SatisfiesAdmittance Y V I) :
    Y = !![((1 / 2 : ℚ) : ℝ), (0 : ℚ); (-1 / 2 : ℚ), (1 : ℚ)] +
      !![((1 : ℚ) : ℝ), (0 : ℚ); (-1 : ℚ), (2 : ℚ)] := by
  have hp := Decomposition.paired_of_checkPaired (by decide +kernel) (by decide)
    hnScaled_checkPaired
  have hG : (fun j : Fin 2 => (⟨![1, 2] j, ![3, 0] j⟩ : Port)) = hnPorts := by
    funext j; fin_cases j <;> rfl
  have hle := Decomposition.dcPortBehavior_le_parallelConn_of_paired (N := hnScaledN)
    (D := hnScaledDec) hnScaledDec_check (p := ⟨0, by decide⟩)
    (q := ⟨1, by decide⟩) (by decide) (by decide) (ports := fun _ => hnPorts) (by decide +kernel)
    (x := ![1, 2]) (z := ![3, 0]) (by decide) (by decide) (by decide)
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)
    (by rw [hG]; exact hp)
  rw [hG] at hle
  exact admittance_eq_add_of_le
    (R := hnScaled.DCPortBehavior hnPorts 0) (P := hnI.DCPortBehavior hnPorts 0)
    (Q := hn2I.DCPortBehavior hnPorts 0) hY
    (fun V I => admittance_of (by decide +kernel) (by decide) hnI_portForm V I)
    (fun V I => admittance_of (by decide +kernel) (by decide) hn2I_portForm V I)
    (fun V I hVI => by
      rw [dc_inputs_zero rfl, dc_inputs_zero rfl] at *
      exact hle V I hVI)

end CslibFrontierTests.PortWiring
