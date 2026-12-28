/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Electrical.DCEnclosure

/-!
# Tests for the enclosure of a DC reading

Synthetic clients of `CslibFrontier.Languages.Electrical.DCEnclosure`. Every acceptance and
rejection is closed by `decide +kernel`.

* `dividerNet` is a divider from a supply to a feedback pin that also draws a bias current, with a
  capacitor at the pin. The two resistors have `1 %` tolerance and the capacitor `10 %`, the supply
  is anywhere in `[11, 13] V` and the bias current in `[-0.1, 0.5] µA`. The enclosure of the pin
  voltage around the nominal instance is `[2.69694, 3.30006] V` (`divider_enclosure`); the exact
  range is `[2.7052, 3.2998] V`. So `[2.69, 3.31] V` is accepted, and `divider_range` holds at every
  operating point of every admitted instance.
* **Inside the slack.** `[2.7, 3.3] V` holds, as the corner check of
  `CslibFrontier.Languages.Electrical.DCRange` shows, but the enclosure does not reach it and is
  rejected (`tight_rejected`).
* **A parameter that sets two elements.** One factor for both resistors is outside the scope of
  the corner check. The enclosure treats the two values as independent and accepts
  (`shared_check`).
* **Another centre.** The enclosure around an instance at a corner of the box is wider
  (`corner_centre`).
* **Rejected data**: a wrong inverse, a `t` that is too small, a tolerance on a source, a probe at
  a node that does not exist, and a reversed source range.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DCEnclosure

open Cslib.Electrical Cslib.Electrical.Text Cslib.LinearAlgebra

/-- A divider from the supply `vin` to the pin `fb`, with a capacitor at the pin; the pin draws
the current of `I1`. Both sources are input ports. -/
def dividerNet : ParsedNetlist where
  netlist := { nodes := 2, inputs := 2, branches := [⟨1, 0, .voltageSource 0 (some 0)⟩,
    ⟨1, 2, .resistor 30000⟩, ⟨2, 0, .resistor 10000⟩, ⟨2, 0, .currentSource 0 (some 1)⟩,
    ⟨2, 0, .capacitor (1 / 10 ^ 7)⟩] }
  probes := []
  nodeNames := ["vin".toList, "fb".toList]
  branchNames := ["V1".toList, "R1".toList, "R2".toList, "I1".toList, "C1".toList]

/-- One element of nominal value `r` whose factor is within `p` of `1`. -/
def within (n : String) (r p : ℚ) : Tolerance := ⟨[(n.toList, r)], 1 - p, 1 + p⟩

/-- The requirement: the pin voltage within `[2.69, 3.31] V`, for a supply in `[11, 13] V` and a
bias current in `[-0.1, 0.5] µA`. -/
def divider : DCRange where
  tol := [within "R1" 30000 (1 / 100), within "R2" 10000 (1 / 100),
    within "C1" (1 / 10 ^ 7) (1 / 10)]
  nominal := [1, 1, 1]
  reading := .voltage 2 0
  sources := [⟨11, 13⟩, ⟨-1 / 10 ^ 7, 5 / 10 ^ 7⟩]
  lo := some (269 / 100)
  hi := some (331 / 100)

/-- The inverse of the DC matrix of the nominal instance. -/
def inverse : List (List ℚ) :=
  [[0, 0, -1, 0, 0, 0, 0], [0, -7500, -1/4, -1/4, 3/4, 7500, -7500],
    [-1, -1/4, 1/40000, 1/40000, 1/40000, 1/4, -1/4],
    [0, 1/4, -1/40000, -1/40000, -1/40000, -1/4, 1/4],
    [0, -3/4, -1/40000, -1/40000, -1/40000, 3/4, -3/4], [0, 0, 0, 0, 0, -1, 0],
    [0, 0, 0, 0, 0, 0, 1]]

/-- The certificate: the inverse, `v = 1`, and bounds `t` for the currents of the two resistors
(about `0.33 mA`); the capacitor carries none. -/
def cert : RankOneCert :=
  ⟨inverse, [1, 1, 1], [2629899/8000000000, 13147493/40000000000, 0]⟩

/-- The enclosure of the pin voltage. -/
theorem divider_enclosure : divider.enclosure dividerNet [1, 1, 1] cert =
    some ⟨1078777259/400000000, 1320022741/400000000⟩ := by decide +kernel

theorem divider_check : divider.checkEnclosure dividerNet [1, 1, 1] cert = true := by
  decide +kernel

/-- **The accepted case.** At every operating point of every netlist obtained from `dividerNet`
within the tolerances, with the supply and the bias current in their ranges, the pin is between
`2.69 V` and `3.31 V`. -/
theorem divider_range {θ : List ℚ} (hθ : divider.tol.Admits θ)
    {u : Fin (divider.circuit dividerNet θ).inputs → ℝ}
    (hu : (divider.circuit dividerNet θ).InputsWithin divider.sources u)
    {φ : Fin (divider.circuit dividerNet θ).nodes → ℝ}
    {i : Fin (divider.circuit dividerNet θ).branches.length → ℝ}
    (h : (divider.circuit dividerNet θ).IsOperatingPoint u φ i) :
    potential φ 2 ∈ Set.Icc (269 / 100 : ℝ) (331 / 100) := by
  have := ((DCRange.holds_of_checkEnclosure divider_check) θ hθ u hu).2 φ i h
  simpa [DCRange.Within, divider, Probe.eval, potential] using this

/-- **The accepted case is not empty**: every admitted instance has exactly one operating point,
for all inputs in their ranges. -/
theorem divider_unique {θ : List ℚ} (hθ : divider.tol.Admits θ)
    {u : Fin (divider.circuit dividerNet θ).inputs → ℝ}
    (hu : (divider.circuit dividerNet θ).InputsWithin divider.sources u) :
    ∃! z : (Fin (divider.circuit dividerNet θ).nodes → ℝ) ×
        (Fin (divider.circuit dividerNet θ).branches.length → ℝ),
      (divider.circuit dividerNet θ).IsOperatingPoint u z.1 z.2 :=
  ((DCRange.holds_of_checkEnclosure divider_check) θ hθ u hu).1

/-- **Inside the slack.** The pin stays within `[2.7, 3.3] V`: the corner check accepts. The
enclosure is `[2.69694, 3.30006] V` and does not show it. -/
theorem tight_rejected :
    ({ divider with lo := some (27 / 10), hi := some (33 / 10) } : DCRange).check dividerNet =
      true ∧
    ({ divider with lo := some (27 / 10), hi := some (33 / 10) } : DCRange).checkEnclosure
      dividerNet [1, 1, 1] cert = false := by
  decide +kernel

/-- **A parameter that sets two elements.** One factor for both resistors: the corner check
rejects the data, the enclosure accepts the same bounds as for independent values. -/
def shared : DCRange :=
  { divider with
    tol := [⟨[("R1".toList, 30000), ("R2".toList, 10000)], 99 / 100, 101 / 100⟩]
    nominal := [1] }

theorem shared_check : shared.wellPosed dividerNet = false ∧
    shared.checkEnclosure dividerNet [1]
      ⟨inverse, [1, 1], [2629899/8000000000, 13147493/40000000000]⟩ = true := by
  decide +kernel

/-- **Another centre.** Around the instance with `R1` at its lower end the enclosure is
`[2.6916, 3.3508] V`: valid, and wider than around the nominal instance. -/
theorem corner_centre : divider.enclosure dividerNet [99 / 100, 1, 1]
    ⟨[[0, 0, -1, 0, 0, 0, 0],
      [0, -2970000/397, -100/397, -100/397, 297/397, 2970000/397, -2970000/397],
      [-1, -100/397, 1/39700, 1/39700, 1/39700, 100/397, -100/397],
      [0, 100/397, -1/39700, -1/39700, -1/39700, -100/397, 100/397],
      [0, -297/397, -1/39700, -1/39700, -1/39700, 297/397, -297/397], [0, 0, 0, 0, 0, -1, 0],
      [0, 0, 0, 0, 0, 0, 1]], [1, 1, 1],
      [33379487/100000000000, 166871843/500000000000, 0]⟩ =
    some ⟨5342875601629/1985000000000, 6651184398371/1985000000000⟩ := by decide +kernel

/-! ### Rejected data -/

/-- A wrong entry of the inverse, and a `t` that is too small for the currents. -/
theorem wrong_certificate :
    divider.enclosure dividerNet [1, 1, 1]
      ⟨inverse.set 1 [0, -7500, -1/4, -1/4, 3/4, 7500, 7500], cert.v, cert.t⟩ = none ∧
    divider.enclosure dividerNet [1, 1, 1] ⟨inverse, [1, 1, 1], [3/10000, 3/10000, 0]⟩ =
      none := by
  decide +kernel

/-- A tolerance on the supply, a probe at a node that does not exist, and a source range with its
ends reversed. -/
theorem outOfScope :
    ({ divider with tol := [within "V1" 1 (1 / 100)], nominal := [1] } : DCRange).enclosure
      dividerNet [1] ⟨inverse, [1], [1]⟩ = none ∧
    ({ divider with reading := .voltage 3 0 } : DCRange).enclosure dividerNet [1, 1, 1] cert =
      none ∧
    ({ divider with sources := [⟨13, 11⟩] } : DCRange).enclosure dividerNet [1, 1, 1] cert =
      none := by
  decide +kernel

end CslibFrontierTests.DCEnclosure
