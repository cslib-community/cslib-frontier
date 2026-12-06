/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Electrical.ImpedanceBox

/-! # A supply filter with a ferrite bead, certified for every impedance in the bead's table

A ferrite bead from a supply rail to the supply pin of a load, with a decoupling capacitor and the
load at the pin: an L-section (`Cslib.Electrical.LSection`) with the bead as series impedance,
the capacitor as shunt impedance and the load as a conductance.

**The bead** is an impedance-box element. Its only description is a vendor-style table
(`beadPoints`) of typical resistance and reactance at 16 frequencies from 1 MHz to 1 GHz, with a
tolerance of `±25 %` on each, in the format of bead datasheets. The table was written for this
test (it is not a vendor's data): its values are those of a `0.15 Ω` resistance in series with
`1.2 µH ∥ 650 Ω ∥ 1.2 pF`, rounded to three digits (about `600 Ω` at `100 MHz`). The element is the
table `beadTable = ImpedanceTable.ofPoints (1/4) beadPoints`: between two listed frequencies the
impedance lies in the rectangle that contains both points' tolerance rectangles. The results hold
for **every** function `Z` meeting that table, so for any bead whose datasheet table and the hull
assumption are right; no RLC fit is used.

**The capacitor** is a series R–L–C branch (`Cslib.Electrical.seriesRLCImpedance`) with
`C ∈ [80, 120] nF` (`100 nF ± 20 %`), ESL `L ∈ [0.4, 0.6] nH` and ESR `R ∈ [10, 30] mΩ`, every value
of that box (`capBox`), evaluated at `ω = 2 π f`. **The load** is a `5 Ω` resistor (`g = 1/5 S`).

**Results.** For every frequency `f` from `10 MHz` to `1 GHz` the output phasor is at most a tenth
of the input phasor (attenuation at least `20 dB`, `beadFilter_attenuation_20dB`), and from
`10 MHz` to `300 MHz` at most a hundredth (`40 dB`, `beadFilter_attenuation_40dB`). Both follow
from `Cslib.Electrical.norm_le_of_lsectionBandCheck` with one piece per table row, each checked
by `decide +kernel` at the 16 corners of the bead's rectangle and the capacitor's impedance
rectangle on the row's band.

**A rejection is inconclusive.** On the last row (`700 MHz – 1 GHz`) the checker rejects the
certificate's direction at `γ = 1/31` (about `29.8 dB`, `check_lastRow_gamma_1_31_rejected`): that
direction's corners only give about `28.5 dB`, and an untrusted search finds no direction that
reaches `30 dB`, neither on the whole row (best about `28.8 dB`) nor on narrow bands next to
`1 GHz`. The box itself still guarantees more than
`30 dB` there: its rational bounds give `‖z‖ ≥ 98.8`, `‖z_c‖ ≤ 3.77` and `Re z_c ≥ 0.01`, and the
reverse triangle inequality with `‖1 + z_c / 5‖² = 1 + 0.4 Re z_c + 0.04 ‖z_c‖²` gives
`‖D‖ / ‖z_c‖ > 31.8 > √1000`. The checker cannot see this because it bounds `‖z_c‖` and
`Re (c D)` separately; this bound is not formalized here.

The piece directions come from an untrusted exact generator (not committed).
-/

set_option linter.privateModule false

open Complex Real Cslib.LinearAlgebra Cslib.Electrical

namespace CslibFrontierTests.FerriteBeadFilter

/-- The vendor-style bead table: frequency in hertz, typical resistance and reactance in ohms. -/
def beadPoints : List ImpedancePoint :=
  [⟨1000000, 237 / 1000, 377 / 50⟩,
   ⟨2000000, 1 / 2, 151 / 10⟩,
   ⟨5000000, 117 / 50, 188 / 5⟩,
   ⟨10000000, 222 / 25, 374 / 5⟩,
   ⟨20000000, 174 / 5, 146⟩,
   ⟨30000000, 386 / 5, 210⟩,
   ⟨50000000, 204, 302⟩,
   ⟨70000000, 363, 323⟩,
   ⟨100000000, 571, 212⟩,
   ⟨130000000, 650, 169 / 10⟩,
   ⟨160000000, 613, -150⟩,
   ⟨200000000, 500, -274⟩,
   ⟨300000000, 271, -320⟩,
   ⟨500000000, 105, -239⟩,
   ⟨700000000, 273 / 5, -180⟩,
   ⟨1000000000, 27, -129⟩]

/-- The bead as an impedance-box element: the hull of the `±25 %` rectangles of consecutive
points, per band between listed frequencies. -/
def beadTable : ImpedanceTable := ImpedanceTable.ofPoints (1 / 4) beadPoints

/-- The decoupling capacitor's box: ESR `10–30 mΩ`, ESL `0.4–0.6 nH`, `80–120 nF`. -/
def capBox : RLCBox := ⟨⟨1 / 100, 3 / 100, 4 / 10000000000, 6 / 10000000000⟩,
  8 / 100000000, 12 / 100000000⟩

/-- The capacitor's impedance bounds on a band in hertz. -/
def capShunt (B : FreqBand) : ImmittanceBounds := capBox.impedanceBounds B.ofHertz

/-- The load conductance, `1 / (5 Ω)`. -/
def loadG : ℚ := 1 / 5

/-- The capacitor's impedance at the frequency `f` in hertz. -/
noncomputable def capZ (R L C f : ℝ) : ℂ := seriesRLCImpedance R L C ((2 * π * f : ℝ) * I)

/-- The capacitor's bounds hold on every band in hertz with a positive lower edge. -/
theorem capShunt_holds {R L C : ℝ} (hm : capBox.Mem R L C) (B : FreqBand) (hB : 0 < B.lo)
    (f : ℝ) (hf : 0 ≤ f) (hfB : B.Mem f) : (capShunt B).Holds (capZ R L C f) := by
  have hB' : (0 : ℝ) < B.lo := by exact_mod_cast hB
  have hf0 : 0 < f := by
    have := hfB.1
    rw [abs_of_nonneg hf] at this
    exact hB'.trans_le this
  exact RLCBox.impedance_holds (by decide +kernel) hm (by positivity) (FreqBand.mem_ofHertz hfB)

/-- The certificate: one piece per table row from `10 MHz` to `1 GHz`, with its direction. -/
def pieces : List LPiece :=
  [⟨10000000, 20000000, 3, 222 / 1001, -75 / 77⟩,
   ⟨20000000, 30000000, 4, 311 / 1001, -950 / 1001⟩,
   ⟨30000000, 50000000, 5, 70 / 143, -872 / 1001⟩,
   ⟨50000000, 70000000, 6, 669 / 1001, -743 / 1001⟩,
   ⟨70000000, 100000000, 7, 842 / 1001, -540 / 1001⟩,
   ⟨100000000, 130000000, 8, 958 / 1001, -41 / 143⟩,
   ⟨130000000, 160000000, 9, 999 / 1001, 3 / 77⟩,
   ⟨160000000, 200000000, 10, 965 / 1001, 263 / 1001⟩,
   ⟨200000000, 300000000, 11, 892 / 1001, 453 / 1001⟩,
   ⟨300000000, 500000000, 12, 773 / 1001, 634 / 1001⟩,
   ⟨500000000, 700000000, 13, 684 / 1001, 730 / 1001⟩,
   ⟨700000000, 1000000000, 14, 705 / 1001, 710 / 1001⟩]

/-- The `20 dB` band check on `10 MHz – 1 GHz`. -/
theorem check_20dB :
    lsectionBandCheck beadTable capShunt loadG (1 / 10) 10000000 1000000000 pieces = true := by
  decide +kernel

/-- The `40 dB` band check on `10–300 MHz`, with the first nine pieces. -/
theorem check_40dB :
    lsectionBandCheck beadTable capShunt loadG (1 / 100) 10000000 300000000 (pieces.take 9) =
      true := by
  decide +kernel

/-- **At least `20 dB` of attenuation from `10 MHz` to `1 GHz`**, for every bead impedance
meeting the table, every capacitor value of the box and every phasor solution of the filter. -/
theorem beadFilter_attenuation_20dB {Z : ℝ → ℂ} (hZ : beadTable.Holds Z) {R L C : ℝ}
    (hm : capBox.Mem R L C) {f : ℝ} (hf : f ∈ Set.Icc (10 ^ 7) (10 ^ 9)) {vin vout ic : ℂ}
    (h : LSection (Z f) (capZ R L C f) loadG vin vout ic) : ‖vout‖ ≤ 1 / 10 * ‖vin‖ := by
  have := norm_le_of_lsectionBandCheck check_20dB hZ (Zc := capZ R L C)
    (fun p _ => capShunt_holds hm p.band)
    (f := f) (by norm_num; linarith [hf.1]) (by norm_num; linarith [hf.2]) h
  simpa using this

/-- **At least `40 dB` of attenuation from `10 MHz` to `300 MHz`**, for every bead impedance
meeting the table and every capacitor value of the box. -/
theorem beadFilter_attenuation_40dB {Z : ℝ → ℂ} (hZ : beadTable.Holds Z) {R L C : ℝ}
    (hm : capBox.Mem R L C) {f : ℝ} (hf : f ∈ Set.Icc (10 ^ 7) (3 * 10 ^ 8)) {vin vout ic : ℂ}
    (h : LSection (Z f) (capZ R L C f) loadG vin vout ic) : ‖vout‖ ≤ 1 / 100 * ‖vin‖ := by
  have := norm_le_of_lsectionBandCheck check_40dB hZ (Zc := capZ R L C)
    (fun p _ => capShunt_holds hm p.band)
    (f := f) (by norm_num; linarith [hf.1]) (by norm_num; linarith [hf.2]) h
  simpa using this

/-- **The checker rejects this direction at `γ = 1/31`** (about `29.8 dB`) on the last row
(`700 MHz – 1 GHz`): at the corners of the bead's rectangle (down to about `100 Ω`) and of the
capacitor's (about `3.8 Ω` at `1 GHz` from its ESL), `γ Re (c D) ≥ H` needs `γ` about `1/26.7`
(`28.5 dB`). The rejection is inconclusive: the box guarantees more than `30 dB` on this row by
the reverse triangle bound of the module docstring. -/
theorem check_lastRow_gamma_1_31_rejected :
    lsectionBandCheck beadTable capShunt loadG (1 / 31) 700000000 1000000000
      [⟨700000000, 1000000000, 14, 705 / 1001, 710 / 1001⟩] = false := by
  decide +kernel

/-- A piece whose band leaves its table row is rejected. -/
theorem check_wrong_row_rejected :
    lsectionBandCheck beadTable capShunt loadG (1 / 10) 10000000 30000000
      [⟨10000000, 30000000, 3, 222 / 1001, -75 / 77⟩] = false := by
  decide +kernel

/-- **A disc region**: on `300–500 MHz` the bead's rectangle lies in the disc of radius `171 Ω`
about its center, and the disc check accepts `20 dB` there, but not `40 dB`. -/
theorem check_disc :
    lsectionOk (.disc (835 / 4) (-2317 / 8) 171) (capShunt ⟨300000000, some 500000000⟩) loadG
      (773 / 1001) (634 / 1001) (1 / 10) = true ∧
    lsectionOk (.disc (835 / 4) (-2317 / 8) 171) (capShunt ⟨300000000, some 500000000⟩) loadG
      (773 / 1001) (634 / 1001) (1 / 100) = false := by
  decide +kernel

/-- **The table hypothesis is satisfiable**: the frequencies of `beadPoints` increase strictly, so
the step function of the listed typical values meets the bead table, and the attenuation theorems
are not vacuous. -/
theorem beadTable_holds_step : beadTable.Holds (ImpedanceTable.stepImpedance beadPoints) :=
  ImpedanceTable.ofPoints_holds_stepImpedance _ (by decide)

/-- Three points of resistance `1`, `2` and `3`, all at frequency `1`. -/
def repeatedPoints : List ImpedancePoint := [⟨1, 1, 0⟩, ⟨1, 2, 0⟩, ⟨1, 3, 0⟩]

/-- **The strict increase is needed**: with three points at one frequency and no tolerance, the
step function takes the last value `3` at that frequency, outside the first row `[1, 2]`. -/
theorem repeatedPoints_step_fails :
    ¬ (ImpedanceTable.ofPoints 0 repeatedPoints).Holds
      (ImpedanceTable.stepImpedance repeatedPoints) := by
  intro h
  have hmem : (⟨⟨1, some 1⟩, ImpedanceTable.hullRegion 0 ⟨1, 1, 0⟩ ⟨1, 2, 0⟩⟩ : ImpedanceRow) ∈
      ImpedanceTable.ofPoints 0 repeatedPoints := List.mem_cons_self
  have := h _ hmem 1 zero_le_one ⟨by norm_num, fun b hb => by
    obtain rfl := Option.mem_some_iff.1 hb; norm_num⟩
  norm_num [repeatedPoints, ImpedanceTable.stepImpedance, ImpedanceTable.hullRegion,
    ZRegion.Mem] at this

end CslibFrontierTests.FerriteBeadFilter
