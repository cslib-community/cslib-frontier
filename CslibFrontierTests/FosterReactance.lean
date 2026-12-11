/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Electrical.FosterReactance

/-! # Foster's reactance theorem: a realization and two refutations

* `inductor_realizes`: a `2 H` inductor realizes `F (s) = 2 s` (with no exceptional points), so
  the realization hypothesis of the Foster theorems is satisfiable.
* `lossy_not_lc`: `F (s) = 1 + 2 s` (an inductor with a `1 Ω` series resistance) has
  `Re F (i) = 1 ≠ 0`, so no lossless netlist realizes it.
* `negInductor_not_lc`: `F (s) = -s` has a decreasing reactance on `[1, 2]`, so no lossless
  netlist realizes it.
-/

open Complex Polynomial Cslib.Electrical Cslib.LinearAlgebra

set_option linter.privateModule false

namespace CslibFrontierTests.FosterReactance

/-- A `2 H` inductor from node 1 to ground. -/
def inductor : Netlist := ⟨1, 0, [⟨1, 0, .inductor 2⟩]⟩

/-- The port across it. -/
def port : Port := ⟨1, 0⟩

/-- `F (s) = 2 s`. -/
def twoS : Immittance := ⟨[0, 2], [1]⟩

theorem inductor_impedanceAt (s : ℂ) : inductor.ImpedanceAt port s (2 * s) := by
  refine ⟨⟨![2 * s, 1], ![1, 1], ⟨fun k => ?_, fun b => ?_⟩, fun _ => ?_⟩, ?_⟩
  · fin_cases k <;> erw [Fin.sum_univ_two] <;>
      simp +decide [inductor, port, Branch.incidence, Netlist.portNode]
  · fin_cases b
    · change 2 * s - 0 = s * ((2 : ℚ) : ℂ) * 1
      push_cast; ring
    · change (1 : ℂ) = ((1 : ℚ) : ℂ) * (1 - 0)
      push_cast; ring
  · simp [potential, port, inductor, Netlist.portNode, Netlist.withPorts]
  · rintro V I ⟨φ, i, h, hV⟩
    obtain ⟨hV0, hI0⟩ := hV 0
    have hk := h.kcl ⟨0, by simp [inductor, Netlist.withPorts]⟩
    have h0 := h.law ⟨0, by simp [inductor, Netlist.withPorts]⟩
    have h1 := h.law ⟨1, by simp [inductor, Netlist.withPorts]⟩
    erw [Fin.sum_univ_two] at hk
    change ((1 - 0 : ℚ) : ℂ) * i ⟨0, by simp [inductor, Netlist.withPorts]⟩ +
      ((0 - 1 : ℚ) : ℂ) * i ⟨1, by simp [inductor, Netlist.withPorts]⟩ = 0 at hk
    change potential φ 1 - potential φ 0 =
      s * ((2 : ℚ) : ℂ) * i ⟨0, by simp [inductor, Netlist.withPorts]⟩ at h0
    change i ⟨1, by simp [inductor, Netlist.withPorts]⟩ =
      ((1 : ℚ) : ℂ) * (potential φ 2 - potential φ 0) at h1
    change V 0 = potential φ 1 - potential φ 0 at hV0
    change I 0 = potential φ 2 at hI0
    have hz : potential φ 0 = 0 := by simp [potential]
    push_cast at h0 h1 hk
    rw [hV0, hI0]
    linear_combination h0 + 2 * s * hk + 2 * s * h1 - 2 * s * hz

/-- **A `2 H` inductor realizes `2 s`**, at every `s`. -/
theorem inductor_realizes : inductor.RealizesImpedance port twoS :=
  ⟨∅, Set.finite_empty, fun s _ _ _ => by
    have : twoS.eval s = 2 * s := by
      simp [Immittance.eval_def, twoS, Polynomial.ofCoeffList_cons, Polynomial.ofCoeffList_nil]
    rw [this]
    exact inductor_impedanceAt s⟩

/-- `F (s) = 1 + 2 s`, a lossy inductor. -/
def lossy : Immittance := ⟨[1, 2], [1]⟩

/-- **No lossless netlist realizes a lossy inductor**: `Re F (i) = 1`. -/
theorem lossy_not_lc {c : Netlist} (hc : c.isLC = true) (p : Port) :
    ¬ c.RealizesImpedance p lossy :=
  Netlist.not_realizesImpedance_of_fosterRefutes (w := .realPart 1) (by decide +kernel) hc p

/-- `F (s) = -s`, a negative inductor. -/
def negInductor : Immittance := ⟨[0, -1], [1]⟩

/-- **No lossless netlist realizes a negative inductor**: its reactance `-ω` decreases on
`[1, 2]`. -/
theorem negInductor_not_lc {c : Netlist} (hc : c.isLC = true) (p : Port) :
    ¬ c.RealizesImpedance p negInductor :=
  Netlist.not_realizesImpedance_of_fosterRefutes (w := .decrease 1 2) (by decide +kernel) hc p

end CslibFrontierTests.FosterReactance
