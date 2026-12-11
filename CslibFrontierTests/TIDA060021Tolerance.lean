/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

public import CslibFrontierTests.TIDA060021ToleranceFastBoard
import CslibFrontierTests.TIDA060021ToleranceFastBoardCheck
import CslibFrontierTests.TIDA060021ToleranceSlowBoardCheck
import CslibFrontierTests.TIDA060021ToleranceSlowIdealCheck
import CslibFrontierTests.TIDA060021ToleranceFastIdealCheck
import CslibFrontierTests.TIDA060021ToleranceSlowOpBoardCheck
import CslibFrontierTests.TIDA060021ToleranceFastOpBoardCheck
import CslibFrontierTests.TIDA060021ToleranceSlowOpIdealCheck
import CslibFrontierTests.TIDA060021ToleranceFastOpIdealCheck

/-! # TIDA-060021: tolerance corners of the stop-band specification

The tolerance corners of the pilot #9374 (milestone 6), for the flattened fourth-order board of
`CslibFrontierTests.TIDA060021Board`. That file certifies the nominal design against the
stop-band target of TIDUEH7B Table 1 (p. 2), 40 dB from 4.53 MHz, under several readings. Here
the component values move within declared boxes, and for each of the two readings below the file
gives a corner of the box where it holds on all of `[4.53 MHz, ∞)` and a corner where it fails at
an exact witness frequency. (The third reading of that file, `‖H‖ ≤ 1` at J3 with the output
divider counted as attenuation, is not treated here.) Every corner is a netlist text read by
`Cslib.Electrical.Text.parse`, accepted by `checkText` (exponential stability and the
realization), shown to lie in its box by `withinBox`, and checked by the kernel
(`decide +kernel`). The certificates come from an untrusted exact generator.

**Scope.** These are statements about the nominal design under the macromodel of
`CslibFrontierTests.TIDA060021` and the boxes below, evaluated at corners. They are not a
certificate over the whole box, and they do not cover the error of the macromodel beyond the
declared op-amp box.

## The boxes

* **The BOM box** (`bomTol`): `R1`, `R2`, `R3`, `R5`, `R6`, `R8`, `R9` within `1 %` and the C0G
  capacitors `C8`, `C9`, `C12`, `C13` within `5 %` (BOM TIDRZ56). The `50 Ω` generator and the
  `50 Ω` load are test equipment and stay fixed.
* **The declared op-amp box** (`opTol`), an assumption: in each section the gain–bandwidth and
  the second pole of the macromodel within `20 %` of the fit (`70.0 MHz`, `95.0 MHz`), either
  way, through `CP` and `CX`. The other macromodel values stay at the fit.

`withinBox tol nom c` checks that the netlist `c` is the nominal netlist `nom` (`boardParsed` or
`idealParsed` of the monolithic file) with only the listed values moved, each within its range.

## The readings

The probe of every corner is the U1B output `voB`. The output divider `R9`/`50 Ω` is a constant
factor at each corner, so the attenuation relative to DC is the same at `voB` as at J3.

* **Relative to DC**: `‖H (2π f i)‖ ≤ ‖H 0‖ / 100` for `f ≥ 4.53 MHz`.
* **Unity at the op-amp output**: `‖H (2π f i)‖ ≤ 1` for `f ≥ 4.53 MHz`, with the `50 Ω`
  generator (the `Board` corners) or with an ideal source at J4 (the `Ideal` corners). In the
  monolithic file this is `‖H‖ ≤ 500 / 999` at J3.

## Corners

The search (untrusted, over the vertices of each box) finds the same two vertices extreme for all
readings: the **slow** corner (`R3`, `R6`, `R9` at `-1 %`, the other resistors at `+1 %`, the
capacitors at `+5 %`; in the joint box also the gain–bandwidth at `-20 %` and the second pole at
`+20 %`) and the **fast** corner (all the other way). Attenuation in dB, as certified (in the
unity rows, the margin below `‖H‖ = 1`; negative means above):

| reading | nominal | slow BOM | fast BOM | slow joint | fast joint |
|---|---|---|---|---|---|
| re DC, `50 Ω` generator | ≥ 39.33, fails | ≥ 41.15 | ≤ 37.45 | ≥ 42.35 | ≤ 36.52 |
| re DC, ideal source | ≥ 39.46, fails | ≥ 41.27 | ≤ 37.59 | ≥ 42.46 | ≤ 36.66 |
| below unity, `50 Ω` generator | holds | ≥ 1.82 | ≤ -1.20 | ≥ 3.02 | ≤ -2.13 |
| below unity, ideal source | fails | ≥ 0.94 | ≤ -2.05 | ≥ 2.13 | ≤ -2.98 |

A `≥` entry holds on all of `[4.53 MHz, ∞)` (`_stopband_db`); a `≤` entry is the attenuation at
the witness `f₀ = 28462896 / (2π) Hz ≈ 4.530010 MHz` (`_violation_db`), where the reading fails
(`_violation`). The nominal column is from the monolithic file. So neither of these two readings
is decided by the BOM box alone: each holds at the slow corner and fails at the fast corner
(`board_bom_corners`, `ideal_bom_corners`, and the same for the joint box).

## Module layout and kernel cost

The eight corners are split across parallel sibling modules so that no single Lean process
accumulates the kernel reduction caches for multiple 10-state netlist checks, resolvents, or
degree-10 Sturm checks at once:

* `TIDA060021ToleranceCore`: shared box predicates (`Element.within`, `withinBox`, `bomTol`,
  `opTol`), algebraic DC-gain helpers (`norm_hzGain_zero`, `dcCheck_of_resolventOk`,
  `dcGain_of_num_chi`), and list-slice assembly (`list_all_of_take_drop`).
* `TIDA060021Tolerance{Slow,Fast}{,Op}{Board,Ideal}`: one netlist/realization module per
  corner (`parse`, `withinBox`, `checkText`, realization rows, and `RatLTI` definition;
  `TIDA060021ToleranceFastBoard` exports the public interface used by
  `CslibFrontierTests.TIDA060021CapacitorBox`).
* `TIDA060021Tolerance{Slow,Fast}{,Op}{Board,Ideal}Check`: one frequency-check module per
  corner, with factored resolvent check, algebraic DC-gain proof, precomputed gain polynomials,
  and either a single global `rootFreeOn ... 0 none` check plus four 2-band `nonnegOn` blocks
  (slow corners, via `TIDA060021BoardCore.check_of_bandNonnegOk`) or the witness-point check
  (fast corners).
* `TIDA060021Tolerance` (this file): re-exports the public interface and states the four summary
  theorems (`board_bom_corners`, `ideal_bom_corners`, `board_joint_corners`,
  `ideal_joint_corners`).

Every module builds in ~2–20 s with peak private RAM under 1.1 GiB (~2.3 GiB total RSS), down from
~210 s and ~2.8 GiB private RAM (~4.2 GiB total RSS) for the single monolithic file.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.TIDA060021Tolerance

open Set Matrix Real Cslib.LinearAlgebra Cslib.Electrical Cslib.Electrical.Text
open CslibFrontierTests.TIDA060021 CslibFrontierTests.TIDA060021Board

/-! ### Summary -/

/-- **The stop-band readings are not decided by the BOM box** (`50 Ω` generator): `slowBoardText`
and `fastBoardText` are corners of the BOM box around `boardText`; at the first both readings hold
on all of `[4.53 MHz, ∞)`, at the second both fail at `f₀ = 28462896 / (2π) Hz`. -/
theorem board_bom_corners :
    withinBox bomTol boardParsed slowBoardParsed = true ∧
      withinBox bomTol boardParsed fastBoardParsed = true ∧
      (∀ f : ℝ, 4530000 ≤ f → slowBoardGain f ≤ slowBoardGain 0 / 100 ∧ slowBoardGain f ≤ 1) ∧
      4530000 ≤ 28462896 / (2 * π) ∧ fastBoardGain 0 / 100 < fastBoardGain (28462896 / (2 * π)) ∧
        1 < fastBoardGain (28462896 / (2 * π)) :=
  ⟨slowBoard_mem, fastBoard_mem, fun _ h => slowBoard_stopband h, fastBoard_violation⟩

/-- **The stop-band readings are not decided by the BOM box** (ideal source at J4): `slowIdealText`
and `fastIdealText` are corners of the BOM box around `idealText`; at the first both readings hold
on all of `[4.53 MHz, ∞)`, at the second both fail at `f₀ = 28462896 / (2π) Hz`. -/
theorem ideal_bom_corners :
    withinBox bomTol idealParsed slowIdealParsed = true ∧
      withinBox bomTol idealParsed fastIdealParsed = true ∧
      (∀ f : ℝ, 4530000 ≤ f → slowIdealGain f ≤ slowIdealGain 0 / 100 ∧ slowIdealGain f ≤ 1) ∧
      4530000 ≤ 28462896 / (2 * π) ∧ fastIdealGain 0 / 100 < fastIdealGain (28462896 / (2 * π)) ∧
        1 < fastIdealGain (28462896 / (2 * π)) :=
  ⟨slowIdeal_mem, fastIdeal_mem, fun _ h => slowIdeal_stopband h, fastIdeal_violation⟩

/-- **The stop-band readings are not decided by the BOM box and the declared op-amp box** (`50 Ω`
generator): `slowOpBoardText` and `fastOpBoardText` are corners of the BOM box and the declared
op-amp box around `boardText`; at the first both readings hold on all of `[4.53 MHz, ∞)`, at the
second both fail at `f₀ = 28462896 / (2π) Hz`. -/
theorem board_joint_corners :
    withinBox (bomTol ++ opTol) boardParsed slowOpBoardParsed = true ∧
      withinBox (bomTol ++ opTol) boardParsed fastOpBoardParsed = true ∧
      (∀ f : ℝ, 4530000 ≤ f → slowOpBoardGain f ≤ slowOpBoardGain 0 / 100 ∧ slowOpBoardGain f ≤ 1) ∧
      4530000 ≤ 28462896 / (2 * π) ∧
      fastOpBoardGain 0 / 100 < fastOpBoardGain (28462896 / (2 * π)) ∧
        1 < fastOpBoardGain (28462896 / (2 * π)) :=
  ⟨slowOpBoard_mem, fastOpBoard_mem, fun _ h => slowOpBoard_stopband h, fastOpBoard_violation⟩

/-- **The stop-band readings are not decided by the BOM box and the declared op-amp box** (ideal
source at J4): `slowOpIdealText` and `fastOpIdealText` are corners of the BOM box and the declared
op-amp box around `idealText`; at the first both readings hold on all of `[4.53 MHz, ∞)`, at the
second both fail at `f₀ = 28462896 / (2π) Hz`. -/
theorem ideal_joint_corners :
    withinBox (bomTol ++ opTol) idealParsed slowOpIdealParsed = true ∧
      withinBox (bomTol ++ opTol) idealParsed fastOpIdealParsed = true ∧
      (∀ f : ℝ, 4530000 ≤ f → slowOpIdealGain f ≤ slowOpIdealGain 0 / 100 ∧ slowOpIdealGain f ≤ 1) ∧
      4530000 ≤ 28462896 / (2 * π) ∧
      fastOpIdealGain 0 / 100 < fastOpIdealGain (28462896 / (2 * π)) ∧
        1 < fastOpIdealGain (28462896 / (2 * π)) :=
  ⟨slowOpIdeal_mem, fastOpIdeal_mem, fun _ h => slowOpIdeal_stopband h, fastOpIdeal_violation⟩

end CslibFrontierTests.TIDA060021Tolerance
