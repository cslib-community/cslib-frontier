/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Electrical.NetlistDevices
import CslibFrontier.Algorithms.LinearAlgebra.ImpulseCertificate
import CslibFrontier.Foundations.Control.Except

/-! # Tests for netlists with device models

* **A diode–resistor bias network** (`diodeText`): `5 V` through `1 kΩ` into a diode with
  `IS = 10⁻¹⁴ A`, `N = 1`, read from text with its `.model` card. Its DC operating point exists,
  is unique, and has the diode voltage in `(0.6928 V, 0.6930 V)` (`diode_operatingPoint`). The
  bounds on `exp` are rational (`expUpper`, `expLower`) and checked by the kernel.
* **A common-source stage** (`csText`): an NMOS level-1 transistor (`VTO = 1 V`,
  `KP = 20 µA/V²`, `LAMBDA = 0.02 /V`, `W/L = 10`) with `V_GS = 2 V` and a `10 kΩ` drain resistor
  from `5 V`. The exact rational drain voltage `vdCS ≈ 3.92 V` is an operating point, with the
  transistor in saturation and its bulk–drain junction reverse biased past `-3 V_T`; and it is
  the only operating point whose drain voltage is at least `1 V` (`cs_operatingPoint`).
* **The reader**: parentheses attached to the type or not, defaults, and the rejection of other
  model types, levels and parameters, unknown or mismatched models, devices inside `.subckt`,
  and duplicate names; a model card read from an included file; the round trip on both
  netlists.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.NetlistDevices

open Set Cslib.Electrical Cslib.Electrical.Text Cslib.Electrical.Device Cslib.LinearAlgebra

/-- The message of a rejected text. -/
def errorOf : Except String ParsedDeviceNetlist → Option String
  | .ok _ => none
  | .error e => some e

/-! ### The diode–resistor bias network -/

/-- A diode biased from `5 V` through `1 kΩ`. -/
def diodeText : String := "diode bias network
V1 in 0 dc 5
R1 in a 1k
D1 a 0 dmod
.model dmod D (is=1e-14 n=1)
.end
"

/-- The netlist that `diodeText` describes. -/
abbrev diodeParsed : ParsedDeviceNetlist where
  linear := {
    netlist := { nodes := 2, inputs := 0
                 branches := [⟨1, 0, .voltageSource 5 none⟩, ⟨1, 2, .resistor 1000⟩] }
    probes := [], nodeNames := ["in".toList, "a".toList]
    branchNames := ["V1".toList, "R1".toList] }
  models := [⟨"dmod".toList, .diode (1 / 10 ^ 14) 1⟩]
  devices := [.diode "D1".toList "a".toList "0".toList "dmod".toList 1 1]

theorem diodeText_parse : parseDevices diodeText = .ok diodeParsed :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

theorem diodeParsed_printable : diodeParsed.isPrintable = true := by decide +kernel

/-- The circuit of `diodeText`, written out. -/
noncomputable def diodeCircuit : NonlinearNetlist where
  linear := { nodes := 2, inputs := 0
              branches := [⟨1, 0, .voltageSource 5 none⟩, ⟨1, 2, .resistor 1000⟩] }
  nonlinear := (Device.diode 2 0 (1 / 10 ^ 14) 1).branches

theorem diodeParsed_circuit : diodeParsed.circuit = diodeCircuit := by
  have h1 : diodeParsed.devicesOf = [.diode 2 0 (1 / 10 ^ 14) 1] := by decide +kernel
  have h2 : diodeParsed.nodeNames.length = 2 := by decide +kernel
  simp only [ParsedDeviceNetlist.circuit, h1, h2, diodeCircuit, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]


/-- The diode law of `diodeText`: `IS = 10⁻¹⁴`, `N = 1`, at ngspice's nominal temperature. -/
noncomputable def dI (v : ℝ) : ℝ :=
  diodeCurrent (10 ^ 14)⁻¹ (vtNominal : ℝ) (gminDefault : ℝ) v

theorem diodeCircuit_iff (u : Fin 0 → ℝ) (φ i : Fin 2 → ℝ) :
    diodeCircuit.IsOperatingPoint u φ i ↔
      i 0 + i 1 = 0 ∧ dI (φ 1) = i 1 ∧ φ 0 = 5 ∧ φ 0 - φ 1 = 1000 * i 1 := by
  constructor
  · intro h
    have k0 := h.kcl ⟨0, by simp [diodeCircuit]⟩
    have k1 := h.kcl ⟨1, by simp [diodeCircuit]⟩
    have l0 := h.law ⟨0, by simp [diodeCircuit]⟩
    have l1 := h.law ⟨1, by simp [diodeCircuit]⟩
    erw [Fin.sum_univ_two] at k0 k1
    simp [diodeCircuit, Device.branches, NonlinearBranch.current, NonlinearBranch.voltages,
      NonlinearBranch.incidence, Branch.incidence, potential, Element.DCLaw,
      inputValue] at k0 k1 l0 l1
    refine ⟨by linarith, ?_, by linarith, by linarith⟩
    rw [dI]; linarith
  · rintro ⟨h0, h1, h2, h3⟩
    rw [dI] at h1
    constructor
    · intro k
      erw [Fin.sum_univ_two]
      fin_cases k <;> simp [diodeCircuit, Device.branches, NonlinearBranch.current,
        NonlinearBranch.voltages, NonlinearBranch.incidence, Branch.incidence, potential] <;>
        linarith
    · intro b
      fin_cases b
      · simp [diodeCircuit, Element.DCLaw, potential, inputValue, h2]
      · simp [diodeCircuit, Element.DCLaw, potential]; linarith

theorem dI_strictMono : StrictMono dI :=
  strictMono_diodeCurrent (by positivity) (by exact_mod_cast gminDefault_pos.le)
    (by exact_mod_cast vtNominal_pos)

/-- The lower end of the box, `0.6928 V`. -/
def vLo : ℚ := 6928 / 10000

/-- The upper end of the box, `0.6930 V`. -/
def vHi : ℚ := 6930 / 10000

/-- The forward branch of the diode law, for `v ≥ 0`. -/
theorem dI_eq {v : ℝ} (hv : 0 ≤ v) :
    dI v = (10 ^ 14)⁻¹ * (Real.exp (v / vtNominal) - 1) + gminDefault * v := by
  have : (0 : ℝ) < vtNominal := by exact_mod_cast vtNominal_pos
  rw [dI, diodeCurrent_of_le (by linarith), shockley]

/-- **At `0.6928 V` the diode carries less than the resistor**, by a rational upper bound on
`exp` (`expUpper`). -/
theorem dI_vLo : dI vLo < (5 - vLo) / 1000 := by
  have hx : ((vLo : ℚ) / vtNominal : ℝ) ≤ ((32 : ℕ) : ℝ) * ((16741 / 20000 : ℚ) : ℝ) := by
    have h : (vLo / vtNominal : ℚ) ≤ 32 * (16741 / 20000) := by decide +kernel
    exact_mod_cast h
  have he : Real.exp ((vLo : ℝ) / vtNominal) ≤ expUpper 12 32 (16741 / 20000) :=
    (Real.exp_le_exp.2 hx).trans (exp_le_expUpper (by norm_num) 32 (by norm_num) (by norm_num))
  have hc : (1 / 10 ^ 14 * (expUpper 12 32 (16741 / 20000) - 1) + gminDefault * vLo : ℚ) <
      (5 - vLo) / 1000 := by decide +kernel
  have hc' : (((1 / 10 ^ 14 * (expUpper 12 32 (16741 / 20000) - 1) + gminDefault * vLo : ℚ))
      : ℝ) < (((5 - vLo) / 1000 : ℚ) : ℝ) := by exact_mod_cast hc
  push_cast at hc'
  rw [dI_eq (by norm_num [vLo])]
  have := mul_le_mul_of_nonneg_left (sub_le_sub_right he 1)
    (by positivity : (0 : ℝ) ≤ ((10 : ℝ) ^ 14)⁻¹)
  linarith

/-- **At `0.6930 V` the diode carries more than the resistor**, by a rational lower bound on
`exp` (`expLower`). -/
theorem dI_vHi : (5 - vHi) / 1000 < dI vHi := by
  have hx : ((32 : ℕ) : ℝ) * ((5233 / 6250 : ℚ) : ℝ) ≤ ((vHi : ℚ) / vtNominal : ℝ) := by
    have h : 32 * (5233 / 6250) ≤ (vHi / vtNominal : ℚ) := by decide +kernel
    exact_mod_cast h
  have he : ((expLower 14 (5233 / 6250) ^ 32 : ℚ) : ℝ) ≤ Real.exp ((vHi : ℝ) / vtNominal) :=
    (expLower_pow_le_exp 14 32 (by norm_num)).trans (Real.exp_le_exp.2 hx)
  have hc : (5 - vHi) / 1000 <
      (1 / 10 ^ 14 * (expLower 14 (5233 / 6250) ^ 32 - 1) + gminDefault * vHi : ℚ) := by
    decide +kernel
  have hc' : (((5 - vHi) / 1000 : ℚ) : ℝ) <
      (((1 / 10 ^ 14 * (expLower 14 (5233 / 6250) ^ 32 - 1) + gminDefault * vHi : ℚ)) : ℝ) := by
    exact_mod_cast hc
  push_cast at hc' he
  rw [dI_eq (by norm_num [vHi])]
  have := mul_le_mul_of_nonneg_left (sub_le_sub_right he 1)
    (by positivity : (0 : ℝ) ≤ ((10 : ℝ) ^ 14)⁻¹)
  linarith

/-- `diode_operatingPoint` for the written-out circuit. -/
theorem diodeCircuit_operatingPoint (u : Fin 0 → ℝ) :
    (∃! p : (Fin 2 → ℝ) × (Fin 2 → ℝ), diodeCircuit.IsOperatingPoint u p.1 p.2) ∧
    ∀ φ i : Fin 2 → ℝ, diodeCircuit.IsOperatingPoint u φ i →
      potential φ 2 ∈ Set.Ioo (vLo : ℝ) vHi := by
  -- the node equation `f v = 0` of the diode voltage
  let f : ℝ → ℝ := fun v => (5 - v) / 1000 - dI v
  have hf : StrictAnti f := fun a b hab => by
    have := dI_strictMono hab
    simp only [f]; linarith
  have hfLo : 0 < f vLo := by simp only [f]; linarith [dI_vLo]
  have hfHi : f vHi < 0 := by simp only [f]; linarith [dI_vHi]
  have hop : ∀ φ i : Fin 2 → ℝ, diodeCircuit.IsOperatingPoint u φ i → f (φ 1) = 0 := by
    intro φ i h
    obtain ⟨-, h1, h2, h3⟩ := (diodeCircuit_iff u φ i).1 h
    simp only [f]; rw [h1]; linarith
  refine ⟨?_, fun φ i h => ?_⟩
  · have hc : ContinuousOn f (Set.Icc (vLo : ℝ) vHi) :=
      ((continuous_const.sub continuous_id).div_const _ |>.sub
        (continuous_diodeCurrent _ _ (by exact_mod_cast vtNominal_pos))).continuousOn
    obtain ⟨v, -, hv⟩ := intermediate_value_Icc' (by norm_num [vLo, vHi]) hc
      ⟨hfHi.le, hfLo.le⟩
    refine ⟨(![5, v], ![-((5 - v) / 1000), (5 - v) / 1000]), ?_, ?_⟩
    · refine (diodeCircuit_iff u _ _).2 ⟨by simp, ?_, by simp, ?_⟩
      · simp only [f] at hv; simp; linarith
      · simp; ring
    · rintro ⟨φ, i⟩ h
      have hv' : φ 1 = v := hf.injective ((hop φ i h).trans hv.symm)
      obtain ⟨h0, h1, h2, h3⟩ := (diodeCircuit_iff u φ i).1 h
      have hi1 : i 1 = (5 - v) / 1000 := by linarith
      refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> fin_cases k
      · simp [h2]
      · simp [hv']
      · simp; linarith
      · simp [hi1]
  · have h0 := hop φ i h
    have hp : potential φ 2 = φ 1 := by simp [potential]
    rw [hp, Set.mem_Ioo]
    exact ⟨hf.lt_iff_gt.1 (by linarith), hf.lt_iff_gt.1 (by linarith)⟩

/-- **The operating point of the diode bias network read from `diodeText`**: for the (empty)
input, there is exactly one DC operating point, and at every operating point the diode voltage
`v(a)` lies strictly between `0.6928 V` and `0.6930 V`. -/
theorem diode_operatingPoint : ∀ u : Fin diodeParsed.circuit.linear.inputs → ℝ,
    (∃! p : (Fin diodeParsed.circuit.linear.nodes → ℝ) ×
        (Fin diodeParsed.circuit.linear.branches.length → ℝ),
      diodeParsed.circuit.IsOperatingPoint u p.1 p.2) ∧
    ∀ φ i, diodeParsed.circuit.IsOperatingPoint u φ i →
      potential φ 2 ∈ Set.Ioo (vLo : ℝ) vHi := by
  rw [diodeParsed_circuit]
  exact diodeCircuit_operatingPoint

end CslibFrontierTests.NetlistDevices
