/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

public import CslibFrontierTests.TIDA060021BoardCore
public import CslibFrontierTests.TIDA060021BoardNominal
public import CslibFrontierTests.TIDA060021BoardIdeal
import CslibFrontierTests.TIDA060021BoardNominalBands1
import CslibFrontierTests.TIDA060021BoardNominalBands2
import CslibFrontierTests.TIDA060021BoardNominalBands3
import CslibFrontierTests.TIDA060021BoardIdealBands1
import CslibFrontierTests.TIDA060021BoardIdealBands2
import CslibFrontierTests.TIDA060021BoardIdealBands3

/-! # TIDA-060021: the frequency specification of the flattened fourth-order board

The monolithic frequency certificate of the pilot #9374 (milestone 4, first item, frequency half).
The two MFB stages of `CslibFrontierTests.TIDA060021`, each around the same linear OPA2810
macromodel, are flattened into one netlist with the source and the load. The specification of
TIDUEH7B Table 1 (p. 2) is checked on the full transfer function with the band checks of
`Cslib.LinearAlgebra.RatLTI` (#8974) and the witness-point check `RatLTI.pointOk` (#8991). Every
certificate was produced by an untrusted exact generator and is checked by the kernel
(`decide +kernel`).

**Scope.** Everything below is about the nominal design under the fitted macromodel: the
component values of the schematic and the macromodel of `CslibFrontierTests.TIDA060021`, which
is within about 1.6 dB and 5.2° of the datasheet's open-loop curves (SBOS789C Figure 44) and whose
output impedance is a fitted parameter. Component tolerances (milestone 6 of #9374) and the error
of the macromodel are not covered. A specification that fails here fails for this model; it says
nothing on its own about the board that TI built and measured.

## The two texts

* `boardText`: the `50 Ω` generator `V1`–`RS` drives J4 (the board has no input termination),
  stage 1 (U1A) with `R3`, `C12`, `R2`, `R5`, `C8`, stage 2 (U1B) with `R6`, `C13`, `R1`, `R8`,
  `C9`, then `R9 = 49.9 Ω` into the `50 Ω` load at J3. The probe is J3. The input impedance of
  the board is `412 Ω` at DC (TIDUEH7B Table 1) and changes with frequency, so the generator's
  divider is not a constant factor.
* `idealText`: the same board driven by an ideal source at J4. Its transfer function is the
  transfer from the J4 voltage to J3, which does not depend on the generator.

In both texts the node J3 has only `R9` and the load on it, so the J3 voltage is exactly
`50 / 99.9` of the op-amp output: the output divider is a constant factor. This is read off the
netlist; it is not a separate theorem here.

## How the specification is read

Table 1 lists for the fourth-order board a gain of 40 dB, a cutoff frequency of 1.04 MHz, a
pass-band ripple below 1 dB, a stop-band attenuation of 40 dB and a stop-band cut-off frequency of
4.53 MHz. It does not say relative to what these levels are measured. Figure 6 (p. 6) plots the
response as "Normalized Gain (dB)". The statements below therefore cover each plausible reading:

* **Attenuation relative to the DC gain** of the same transfer function (the normalized gain of
  Figure 6). The constant output divider cancels, so it does not matter whether the level is taken
  at J3 or at the op-amp output. The generator's divider does not cancel, and both texts are
  certified.
* **Attenuation relative to the nominal gain** `100` (40 dB) of Table 1, either at the op-amp
  output, that is `‖H‖ ≤ 500 / 999` at J3, or at J3 with the output divider counted as attenuation,
  `‖H‖ ≤ 1`.
* **Pass-band ripple below 1 dB on `[0, 1.04 MHz]`**, either as no peaking, `‖H‖` at most `1 dB`
  above the DC gain, or as flatness, `‖H‖` within `1 dB` of the DC gain on the whole interval. The
  second reading cannot hold if the cutoff frequency is the `-3 dB` point, and it fails here.
  For the cutoff, the `_cutoff` theorems give two checked inequalities instead: the gain is at
  least the `-3 dB` level up to one frequency and at most it from a slightly higher one.

## What is certified

| | `board` (`50 Ω` generator) | `ideal` (ideal source at J4) |
|---|---|---|
| DC gain to J3 (`_dcGain`) | `44.5643` (`32.98 dB`) | `49.9725` (`33.97 dB`) |
| at most `+1 dB` on `[0, 1.04 MHz]` (`_passband_le`) | holds | holds |
| within `1 dB` of DC (`_flat`) | on `[0, 720 kHz]` | on `[0, 590 kHz]` |
| below DC at `f₁ ≈ 1.03997 MHz` (`_droop`) | at least `2.3 dB` | at least `2.9 dB` |
| `-3 dB` re DC: above to, below from (`_cutoff`) | `1.16`, `1.17` MHz | `1.05`, `1.06` MHz |
| attenuation on `[4.53 MHz, ∞)` re DC (`_stopband`) | at least `39.33 dB` | at least `39.46 dB` |
| `40 dB` re DC fails at `f₀ ≈ 4.530010 MHz` (`_stopband_violation`) | yes | yes |
| `40 dB` re DC holds from (`_stopband_40`) | `4.62 MHz` | `4.61 MHz` |
| `‖H‖ ≤ 500 / 999` on `[4.53 MHz, ∞)` (`_stopband_nominal`) | holds | fails at `f₀` |
| `‖H‖ ≤ 1` on `[4.53 MHz, ∞)` | holds | holds |

The `-3 dB` level is the amplitude ratio `10 ^ (-3 / 20) ≈ 0.70795`, slightly above the
half-power ratio `1 / sqrt 2 ≈ 0.70711` (`-3.0103 dB`). The `_cutoff` theorems are the two bounds
against `10 ^ (-3 / 20)` times the DC gain, one on each side of the bracket; they name no
crossing frequency.

The frequencies `f₁ = 6534320 / (2π) Hz` and `f₀ = 28462896 / (2π) Hz` are exact witness points:
`RatLTI.pointOk` accepts them, so the squared gain there is an exact rational number. In floating
point (untrusted) it gives an attenuation of `39.339 dB` (`board`) and `39.468 dB` (`ideal`) at
`f₀`, so the certified bounds `39.33 dB` and `39.46 dB` are within `0.01 dB` of the true minimum
over `[4.53 MHz, ∞)`.

Each text also has its exact transfer function (`_transferFunction`, numerator of degree 8 over
the characteristic polynomial of degree 10, both with rational coefficients, from the resolvent
check of #8974), exponential stability with its realization (`_guarantee`), and gain bounds on 36
bands covering `[0, ∞)` (`_gain_bands`), with the band edges of the stage certificates plus the
edges named above.

The step band of `boardText` (overshoot and settling) is in
`CslibFrontierTests.TIDA060021BoardStep`, which uses the public `boardLTI` and
`board_realization` of this file.

The bands are checked in rad/s on rational bands slightly wider than the hertz bands
(`GainBand.toFreqBand`), and stated in hertz.

## Module layout and kernel cost

The certificates are split across parallel modules so that no single Lean process accumulates the
kernel reduction cache for all 144 degree-10 Sturm checks at once:

* `TIDA060021BoardCore`: shared decibel/witness lemmas, `rootFreeOn_of_rootFreeOn_zero_none`,
  `check_of_bandNonnegOk`, the transfer-function polynomials and precomputed `|num(iω)|²`/`|χ(iω)|²`
  lists, and the 36-band tables.
* `TIDA060021BoardNominal` and `TIDA060021BoardIdeal`: netlist parsing, `checkText`, realization,
  one combined resolvent + DC-gain check per model, equality with the precomputed gain polynomials,
  one global `rootFreeOn ... 0 none` denominator check (which proves `rootFreeOn` on all 36 bands
  algebraically), and the two witness-point checks.
* `TIDA060021BoardNominalBands1`–`3` and `TIDA060021BoardIdealBands1`–`3`: 12 gain bands per module,
  checked in four independent 3-band `nonnegOn` blocks so the kernel cache is released after each
  block.
* `TIDA060021Board` (this file): re-exports the public interface (`boardParsed`, `boardCert`,
  `boardLTI`, `board_realization`, `idealParsed`, and the shared helper lemmas) and assembles the
  full band checks and specification theorems.

Every module builds in ~3–20 s with peak RSS well under 1.2 GiB (down from ~178 s and ~6.4–8.1 GiB
for the single monolithic file).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.TIDA060021Board

open Set Matrix Real Polynomial Cslib.LinearAlgebra Cslib.Electrical Cslib.Electrical.Text
open CslibFrontierTests.TIDA060021

/-! ### Band assembly and specifications (`50 Ω` generator) -/

/-- The bands of `boardBands` cover `[0, ∞)`, and its sections cover the passband
`[0, 1.04 MHz]`, the flat part `[0, 720 kHz]`, the `-3 dB` bracket and the stopband
`[4.53 MHz, ∞)`. -/
theorem boardBands_cover :
    coversFrom 0 boardBands = true ∧ coversTo 0 1040000 (boardBands.take 11) = true ∧
      coversTo 0 720000 (boardBands.take 8) = true ∧
      coversTo 0 1160000 (boardBands.take 13) = true ∧
      coversFrom 1170000 (boardBands.drop 14) = true ∧
      coversFrom 4530000 (boardBands.drop 25) = true ∧
      coversFrom 4620000 (boardBands.drop 26) = true := by
  decide +kernel

private theorem boardBands_edges : boardBands.all bandEdgesOk = true := by
  decide +kernel

private theorem board_bands_nonneg :
    boardBands.all (bandNonnegOk boardGainNum boardGainDen) = true :=
  list_all_of_three_slices board_bands_nonneg_1 board_bands_nonneg_2 board_bands_nonneg_3

/-- The kernel checks of the gain bands of the flattened board (`50 Ω` generator, `50 Ω` load). -/
theorem board_bands_check : boardBands.all (·.check boardLTI 0) = true :=
  List.all_eq_true.2 fun b hb =>
    check_of_bandNonnegOk (G := boardLTI) (j := 0) (N := boardGainNum) (Q := boardGainDen)
      board_coeffs.1 board_gainNum_eq board_gainDen_eq board_rootFree_zero
      (List.all_eq_true.1 boardBands_edges b hb) (List.all_eq_true.1 board_bands_nonneg b hb)

/-- The band checks, one band at a time. -/
theorem board_bands_check' : ∀ b ∈ boardBands, b.check boardLTI 0 = true :=
  List.all_eq_true.1 board_bands_check

/-- **The gain bands of the flattened board** (`50 Ω` generator, `50 Ω` load): on each band `b` of
`boardBands`,
which together cover `[0, ∞)`, `b.lo ≤ ‖H (2π f i)‖ ≤ b.hi`. -/
theorem board_gain_bands : ∀ b ∈ boardBands, ∀ f : ℝ, b.Mem f →
    b.lo ≤ boardGain f ∧ boardGain f ≤ b.hi := fun b hb _ hf => by
  rw [boardGain_eq]
  exact GainBand.bounds_of_check (board_bands_check' b hb) hf

/-- The rational band-bound checks behind the specification statements: each section of
`boardBands` meets its decibel or amplitude level (the witness-point checks are in
`board_droop_check` and `board_stop_check`). -/
theorem board_levels :
    (boardBands.take 11).all (fun b => dbLe (b.hi ^ 2 /
    (3136718746876250000661500/70386309429300261843147) ^ 2) 1) = true ∧
      (boardBands.take 8).all (fun b => dbGe (b.lo ^ 2 /
    (3136718746876250000661500/70386309429300261843147) ^ 2) (-1)) = true ∧
      (boardBands.take 13).all (fun b => dbGe (b.lo ^ 2 /
    (3136718746876250000661500/70386309429300261843147) ^ 2) (-3)) = true ∧
      (boardBands.drop 14).all (fun b => dbLe (b.hi ^ 2 /
    (3136718746876250000661500/70386309429300261843147) ^ 2) (-3)) = true ∧
      (boardBands.drop 25).all
        (fun b => dbLe (b.hi ^ 2 / (3136718746876250000661500/70386309429300261843147) ^ 2)
    (-(3933/100))) = true ∧
      (boardBands.drop 25).all (fun b => decide (b.hi ≤ 500/999)) = true ∧
      (boardBands.drop 26).all (fun b => decide (b.hi ≤
    (3136718746876250000661500/70386309429300261843147) / 100)) = true := by
  decide +kernel

/-- **No passband peaking** (`50 Ω` generator, `50 Ω` load): on `[0, 1.04 MHz]` the gain stays below
`+1 dB` relative to the DC gain, `‖H (2π f i)‖ ≤ 10 ^ (1 / 20) ‖H 0‖`. -/
theorem board_passband_le {f : ℝ} (h₀ : 0 ≤ f) (h₁ : f ≤ 1040000) :
    boardGain f ≤ (10 : ℝ) ^ (((1 : ℚ) : ℝ) / 20) * boardGain 0 := by
  rw [boardGain_zero, boardGain_eq]
  exact norm_le_db_of_cover (fun b hb => board_bands_check' b (List.mem_of_mem_take hb))
    (List.all_eq_true.1 board_levels.1) (by norm_num)
    (exists_mem_of_coversTo boardBands_cover.2.1 (by simpa using h₀) (by simpa using h₁))

/-- **The flat part of the passband** (`50 Ω` generator, `50 Ω` load): on `[0, 720 kHz]` the gain
is within
`1 dB` of the DC gain, `10 ^ (-1 / 20) ‖H 0‖ ≤ ‖H (2π f i)‖`. -/
theorem board_flat {f : ℝ} (h₀ : 0 ≤ f) (h₁ : f ≤ 720000) :
    (10 : ℝ) ^ (((-1 : ℚ) : ℝ) / 20) * boardGain 0 ≤ boardGain f := by
  rw [boardGain_zero, boardGain_eq]
  exact db_le_norm_of_cover (fun b hb => board_bands_check' b (List.mem_of_mem_take hb))
    (List.all_eq_true.1 board_levels.2.1) (by norm_num)
    (exists_mem_of_coversTo boardBands_cover.2.2.1 (by simpa using h₀) (by simpa using h₁))

/-- **All the kernel checks on `boardLTI`**, assembled from the separately checked pieces in
`TIDA060021BoardNominal` (where the 10-state resolvent is computed once in `board_resolvent_dc`)
and `TIDA060021BoardNominalBands1`–`3`: the resolvent check with the characteristic polynomial and
numerator, the DC gain, the gain checks of every band of `boardBands`, the passband witness point
`ω₁ = 1040000 · 6.283 rad/s` with its squared gain at most `10 ^ (-23/10 / 10) ‖H 0‖²`, and the
stopband witness point `ω₀ = 4530000 · 6.2832 rad/s` with its squared gain above
`(‖H 0‖ / 100)²`. -/
theorem board_checks :
    (boardLTI.resolventOk = true ∧ boardLTI.charCoeffs = boardChi ∧
      boardLTI.numCoeffs 0 0 = boardNum) ∧
    (boardLTI.dcCheck = true ∧ boardLTI.dcGain =
    [[3136718746876250000661500/70386309429300261843147]]) ∧
    boardBands.all (·.check boardLTI 0) = true ∧
    (boardLTI.pointOk ⟨0, none⟩ 6534320 = true ∧
      dbLe (boardLTI.sqGainAt 0 0 6534320 / (3136718746876250000661500/70386309429300261843147) ^
    2) (-(23/10)) = true) ∧
    (boardLTI.pointOk ⟨0, none⟩ 28462896 = true ∧
      ((3136718746876250000661500/70386309429300261843147) / 100) ^ 2 < boardLTI.sqGainAt 0 0
    28462896) :=
  ⟨board_coeffs, board_dc_check, board_bands_check, board_droop_check, board_stop_check⟩

/-- **The `-3 dB` bracket `[1160, 1170] kHz`** (`50 Ω` generator, `50 Ω` load): the gain is at
least `10 ^ (-3 / 20)` times the DC gain up to `1160 kHz` and at most that from `1170 kHz` on.
The level `10 ^ (-3 / 20)` is slightly above the half-power ratio `1 / sqrt 2`. -/
theorem board_cutoff :
    (∀ f : ℝ, 0 ≤ f → f ≤ 1160000 →
      (10 : ℝ) ^ (((-3 : ℚ) : ℝ) / 20) * boardGain 0 ≤ boardGain f) ∧
    (∀ f : ℝ, 1170000 ≤ f → boardGain f ≤ (10 : ℝ) ^ (((-3 : ℚ) : ℝ) / 20) * boardGain 0) := by
  rw [boardGain_zero]
  refine ⟨fun f h₀ h₁ => ?_, fun f h₀ => ?_⟩ <;> rw [boardGain_eq]
  · exact db_le_norm_of_cover (fun b hb => board_bands_check' b (List.mem_of_mem_take hb))
      (List.all_eq_true.1 board_levels.2.2.1) (by norm_num)
      (exists_mem_of_coversTo boardBands_cover.2.2.2.1 (by simpa using h₀) (by simpa using h₁))
  · exact norm_le_db_of_cover (fun b hb => board_bands_check' b (List.mem_of_mem_drop hb))
      (List.all_eq_true.1 board_levels.2.2.2.1) (by norm_num)
      (exists_mem_of_coversFrom boardBands_cover.2.2.2.2.1 (by simpa using h₀))

/-- **The certified stopband attenuation** (`50 Ω` generator, `50 Ω` load): from `4.53 MHz` on the
gain is at least
`3933/100 dB` below the DC gain, `‖H (2π f i)‖ ≤ 10 ^ (-3933/100 / 20) ‖H 0‖`. -/
theorem board_stopband {f : ℝ} (h : 4530000 ≤ f) :
    boardGain f ≤ (10 : ℝ) ^ (((-(3933/100) : ℚ) : ℝ) / 20) * boardGain 0 := by
  rw [boardGain_zero, boardGain_eq]
  exact norm_le_db_of_cover (fun b hb => board_bands_check' b (List.mem_of_mem_drop hb))
    (List.all_eq_true.1 board_levels.2.2.2.2.1) (by norm_num)
    (exists_mem_of_coversFrom boardBands_cover.2.2.2.2.2.1 (by simpa using h))

/-- **`40 dB` from `4.62 MHz` on** (`50 Ω` generator, `50 Ω` load): `‖H (2π f i)‖ ≤ ‖H 0‖ / 100` for
`f ≥ 4.62 MHz`. -/
theorem board_stopband_40 {f : ℝ} (h : 4620000 ≤ f) : boardGain f ≤ boardGain 0 / 100 := by
  rw [boardGain_zero, boardGain_eq]
  have := norm_le_of_cover (fun b hb => board_bands_check' b (List.mem_of_mem_drop hb))
    (List.all_eq_true.1 board_levels.2.2.2.2.2.2)
    (exists_mem_of_coversFrom boardBands_cover.2.2.2.2.2.2 (by simpa using h))
  simpa using this

/-- **Against the nominal gain** (`50 Ω` generator, `50 Ω` load): from `4.53 MHz` on,
`‖H (2π f i)‖ ≤ 500 / 999`, which is `40 dB` below Table 1's nominal gain `100` (`40 dB`) times the
output divider `50 / 99.9`. -/
theorem board_stopband_nominal {f : ℝ} (h : 4530000 ≤ f) : boardGain f ≤ 500 / 999 := by
  rw [boardGain_eq]
  have := norm_le_of_cover (fun b hb => board_bands_check' b (List.mem_of_mem_drop hb))
    (List.all_eq_true.1 board_levels.2.2.2.2.2.1)
    (exists_mem_of_coversFrom boardBands_cover.2.2.2.2.2.1 (by simpa using h))
  norm_num at this ⊢
  exact this

/-! ### Band assembly and specifications (ideal source at J4) -/

/-- The bands of `idealBands` cover `[0, ∞)`, and its sections cover the passband
`[0, 1.04 MHz]`, the flat part `[0, 590 kHz]`, the `-3 dB` bracket and the stopband
`[4.53 MHz, ∞)`. -/
theorem idealBands_cover :
    coversFrom 0 idealBands = true ∧ coversTo 0 1040000 (idealBands.take 11) = true ∧
      coversTo 0 590000 (idealBands.take 6) = true ∧
      coversTo 0 1050000 (idealBands.take 12) = true ∧
      coversFrom 1060000 (idealBands.drop 13) = true ∧
      coversFrom 4530000 (idealBands.drop 25) = true ∧
      coversFrom 4610000 (idealBands.drop 26) = true := by
  decide +kernel

private theorem idealBands_edges : idealBands.all bandEdgesOk = true := by
  decide +kernel

private theorem ideal_bands_nonneg :
    idealBands.all (bandNonnegOk idealGainNum idealGainDen) = true :=
  list_all_of_three_slices ideal_bands_nonneg_1 ideal_bands_nonneg_2 ideal_bands_nonneg_3

/-- The kernel checks of the gain bands of the flattened board (ideal source at J4, `50 Ω` load). -/
theorem ideal_bands_check : idealBands.all (·.check idealLTI 0) = true :=
  List.all_eq_true.2 fun b hb =>
    check_of_bandNonnegOk (G := idealLTI) (j := 0) (N := idealGainNum) (Q := idealGainDen)
      ideal_coeffs.1 ideal_gainNum_eq ideal_gainDen_eq ideal_rootFree_zero
      (List.all_eq_true.1 idealBands_edges b hb) (List.all_eq_true.1 ideal_bands_nonneg b hb)

/-- The band checks, one band at a time. -/
theorem ideal_bands_check' : ∀ b ∈ idealBands, b.check idealLTI 0 = true :=
  List.all_eq_true.1 ideal_bands_check

/-- **The gain bands of the flattened board** (ideal source at J4, `50 Ω` load): on each band `b`
of `idealBands`,
which together cover `[0, ∞)`, `b.lo ≤ ‖H (2π f i)‖ ≤ b.hi`. -/
theorem ideal_gain_bands : ∀ b ∈ idealBands, ∀ f : ℝ, b.Mem f →
    b.lo ≤ idealGain f ∧ idealGain f ≤ b.hi := fun b hb _ hf => by
  rw [idealGain_eq]
  exact GainBand.bounds_of_check (ideal_bands_check' b hb) hf

/-- The rational band-bound checks behind the specification statements: each section of
`idealBands` meets its decibel or amplitude level (the witness-point checks are in
`ideal_droop_check` and `ideal_stop_check`). -/
theorem ideal_levels :
    (idealBands.take 11).all (fun b => dbLe (b.hi ^ 2 /
    (3136718746876250000661500/62768880008968458271647) ^ 2) 1) = true ∧
      (idealBands.take 6).all (fun b => dbGe (b.lo ^ 2 /
    (3136718746876250000661500/62768880008968458271647) ^ 2) (-1)) = true ∧
      (idealBands.take 12).all (fun b => dbGe (b.lo ^ 2 /
    (3136718746876250000661500/62768880008968458271647) ^ 2) (-3)) = true ∧
      (idealBands.drop 13).all (fun b => dbLe (b.hi ^ 2 /
    (3136718746876250000661500/62768880008968458271647) ^ 2) (-3)) = true ∧
      (idealBands.drop 25).all
        (fun b => dbLe (b.hi ^ 2 / (3136718746876250000661500/62768880008968458271647) ^ 2)
    (-(1973/50))) = true ∧
      (idealBands.drop 25).all (fun b => decide (b.hi ≤ 1)) = true ∧
      (idealBands.drop 26).all (fun b => decide (b.hi ≤
    (3136718746876250000661500/62768880008968458271647) / 100)) = true := by
  decide +kernel

/-- **No passband peaking** (ideal source at J4, `50 Ω` load): on `[0, 1.04 MHz]` the gain stays
below
`+1 dB` relative to the DC gain, `‖H (2π f i)‖ ≤ 10 ^ (1 / 20) ‖H 0‖`. -/
theorem ideal_passband_le {f : ℝ} (h₀ : 0 ≤ f) (h₁ : f ≤ 1040000) :
    idealGain f ≤ (10 : ℝ) ^ (((1 : ℚ) : ℝ) / 20) * idealGain 0 := by
  rw [idealGain_zero, idealGain_eq]
  exact norm_le_db_of_cover (fun b hb => ideal_bands_check' b (List.mem_of_mem_take hb))
    (List.all_eq_true.1 ideal_levels.1) (by norm_num)
    (exists_mem_of_coversTo idealBands_cover.2.1 (by simpa using h₀) (by simpa using h₁))

/-- **The flat part of the passband** (ideal source at J4, `50 Ω` load): on `[0, 590 kHz]` the
gain is within
`1 dB` of the DC gain, `10 ^ (-1 / 20) ‖H 0‖ ≤ ‖H (2π f i)‖`. -/
theorem ideal_flat {f : ℝ} (h₀ : 0 ≤ f) (h₁ : f ≤ 590000) :
    (10 : ℝ) ^ (((-1 : ℚ) : ℝ) / 20) * idealGain 0 ≤ idealGain f := by
  rw [idealGain_zero, idealGain_eq]
  exact db_le_norm_of_cover (fun b hb => ideal_bands_check' b (List.mem_of_mem_take hb))
    (List.all_eq_true.1 ideal_levels.2.1) (by norm_num)
    (exists_mem_of_coversTo idealBands_cover.2.2.1 (by simpa using h₀) (by simpa using h₁))

/-- **All the kernel checks on `idealLTI`**, assembled from the separately checked pieces in
`TIDA060021BoardIdeal` (where the 10-state resolvent is computed once in `ideal_resolvent_dc`)
and `TIDA060021BoardIdealBands1`–`3`: the resolvent check with the characteristic polynomial and
numerator, the DC gain, the gain checks of every band of `idealBands`, the passband witness point
`ω₁ = 1040000 · 6.283 rad/s` with its squared gain at most `10 ^ (-29/10 / 10) ‖H 0‖²`, and the
stopband witness point `ω₀ = 4530000 · 6.2832 rad/s` with its squared gain above
`(‖H 0‖ / 100)²` and `(500 / 999)²`. -/
theorem ideal_checks :
    (idealLTI.resolventOk = true ∧ idealLTI.charCoeffs = idealChi ∧
      idealLTI.numCoeffs 0 0 = idealNum) ∧
    (idealLTI.dcCheck = true ∧ idealLTI.dcGain =
    [[3136718746876250000661500/62768880008968458271647]]) ∧
    idealBands.all (·.check idealLTI 0) = true ∧
    (idealLTI.pointOk ⟨0, none⟩ 6534320 = true ∧
      dbLe (idealLTI.sqGainAt 0 0 6534320 / (3136718746876250000661500/62768880008968458271647) ^
    2) (-(29/10)) = true) ∧
    (idealLTI.pointOk ⟨0, none⟩ 28462896 = true ∧
      ((3136718746876250000661500/62768880008968458271647) / 100) ^ 2 < idealLTI.sqGainAt 0 0
    28462896 ∧
      (500 / 999 : ℚ) ^ 2 < idealLTI.sqGainAt 0 0 28462896) :=
  ⟨ideal_coeffs, ideal_dc_check, ideal_bands_check, ideal_droop_check, ideal_stop_check⟩

/-- **The `-3 dB` bracket `[1050, 1060] kHz`** (ideal source at J4, `50 Ω` load): the gain is at
least `10 ^ (-3 / 20)` times the DC gain up to `1050 kHz` and at most that from `1060 kHz` on.
The level `10 ^ (-3 / 20)` is slightly above the half-power ratio `1 / sqrt 2`. -/
theorem ideal_cutoff :
    (∀ f : ℝ, 0 ≤ f → f ≤ 1050000 →
      (10 : ℝ) ^ (((-3 : ℚ) : ℝ) / 20) * idealGain 0 ≤ idealGain f) ∧
    (∀ f : ℝ, 1060000 ≤ f → idealGain f ≤ (10 : ℝ) ^ (((-3 : ℚ) : ℝ) / 20) * idealGain 0) := by
  rw [idealGain_zero]
  refine ⟨fun f h₀ h₁ => ?_, fun f h₀ => ?_⟩ <;> rw [idealGain_eq]
  · exact db_le_norm_of_cover (fun b hb => ideal_bands_check' b (List.mem_of_mem_take hb))
      (List.all_eq_true.1 ideal_levels.2.2.1) (by norm_num)
      (exists_mem_of_coversTo idealBands_cover.2.2.2.1 (by simpa using h₀) (by simpa using h₁))
  · exact norm_le_db_of_cover (fun b hb => ideal_bands_check' b (List.mem_of_mem_drop hb))
      (List.all_eq_true.1 ideal_levels.2.2.2.1) (by norm_num)
      (exists_mem_of_coversFrom idealBands_cover.2.2.2.2.1 (by simpa using h₀))

/-- **The certified stopband attenuation** (ideal source at J4, `50 Ω` load): from `4.53 MHz` on
the gain is at least
`1973/50 dB` below the DC gain, `‖H (2π f i)‖ ≤ 10 ^ (-1973/50 / 20) ‖H 0‖`. -/
theorem ideal_stopband {f : ℝ} (h : 4530000 ≤ f) :
    idealGain f ≤ (10 : ℝ) ^ (((-(1973/50) : ℚ) : ℝ) / 20) * idealGain 0 := by
  rw [idealGain_zero, idealGain_eq]
  exact norm_le_db_of_cover (fun b hb => ideal_bands_check' b (List.mem_of_mem_drop hb))
    (List.all_eq_true.1 ideal_levels.2.2.2.2.1) (by norm_num)
    (exists_mem_of_coversFrom idealBands_cover.2.2.2.2.2.1 (by simpa using h))

/-- **`40 dB` from `4.61 MHz` on** (ideal source at J4, `50 Ω` load): `‖H (2π f i)‖ ≤ ‖H 0‖ / 100`
for
`f ≥ 4.61 MHz`. -/
theorem ideal_stopband_40 {f : ℝ} (h : 4610000 ≤ f) : idealGain f ≤ idealGain 0 / 100 := by
  rw [idealGain_zero, idealGain_eq]
  have := norm_le_of_cover (fun b hb => ideal_bands_check' b (List.mem_of_mem_drop hb))
    (List.all_eq_true.1 ideal_levels.2.2.2.2.2.2)
    (exists_mem_of_coversFrom idealBands_cover.2.2.2.2.2.2 (by simpa using h))
  simpa using this

/-- **Against the nominal gain** (ideal source at J4, `50 Ω` load): from `4.53 MHz` on the gain to
J3 is at most `1`, `40 dB` below Table 1's nominal gain `100`; but at the stopband witness `f₀` it
exceeds `500 / 999`, `40 dB` below the nominal gain times the output divider `50 / 99.9`. -/
theorem ideal_stopband_nominal :
    (∀ f : ℝ, 4530000 ≤ f → idealGain f ≤ 1) ∧
      500 / 999 < idealGain (28462896 / (2 * π)) := by
  refine ⟨fun f h => ?_, ?_⟩
  · rw [idealGain_eq]
    have := norm_le_of_cover (fun b hb => ideal_bands_check' b (List.mem_of_mem_drop hb))
      (List.all_eq_true.1 ideal_levels.2.2.2.2.2.1)
      (exists_mem_of_coversFrom idealBands_cover.2.2.2.2.2.1 (by simpa using h))
    simpa using this
  · rw [idealGain_eq]
    have := lt_norm_of_pointOk ideal_stop_check.1 (c := 500 / 999) (by norm_num)
      ideal_stop_check.2.2
    norm_num at this ⊢
    exact this

end CslibFrontierTests.TIDA060021Board
