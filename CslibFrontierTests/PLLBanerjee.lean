/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests: the charge-pump PLL pilot)

public import CslibFrontier.Languages.Electrical.ReturnRatio
public import CslibFrontier.Algorithms.LinearAlgebra.PolytopeLyapunovCertificate
public import CslibFrontier.Algorithms.LinearAlgebra.ImpulseCertificate
import CslibFrontier.Tactic.DecideParse
import Mathlib.Analysis.Real.Pi.Bounds

/-! # A charge-pump PLL around lock, from netlist text, over a loop-gain box

The pilot of #9894: the linear ("averaged") model of a charge-pump phase-locked loop around lock,
certified for every loop gain in a declared box. The design is Dean Banerjee's second-order loop
filter design (*PLL Performance, Simulation, and Design*, 5th ed., TI SNAA106C, May 2017,
Chapter 38, Appendix A, pp. 342–343): `KPD = 1 mA` per cycle of phase error, `KVCO = 60 MHz/V`,
`fVCO = 1960 MHz`, `fPD = 50 kHz`, a loop bandwidth of `10 kHz` with `49.2°` of phase margin
(p. 342), and the results `N = 39200`, `C1 = 0.145 nF`, `C2 = 0.906 nF`, `R2 = 47.776 kΩ`
(p. 343), with the loop filter of Figure 38.1 (p. 339).

## The model

`pll2Text` is the loop in the error coordinates of #9894: the phase error `θe` (cycles) is the
voltage of the capacitor `CE`, whose value is the divider `N`, the input `IREF` is `N` times the
reference frequency (the output frequency the loop is asked for, in hertz), `GVCO` draws the
divided VCO frequency `KVCO v_tune` from the `θe` node, `GCP` is the charge pump and `EVCO` reads
the VCO frequency `f_VCO = KVCO v_tune` for the probe. So `N θe' = IREF - f_VCO`, and the
transfer function from `IREF` to the probe is the jitter transfer `H = L / (1 + L)` of
Banerjee's Eq. 15.8–15.9 (p. 116), from reference phase to divided output phase. The open loop
`L` is the return ratio of `GVCO` (`pll2Loop`, from #9895 milestone 3), which is exactly the
hand-written loop of `CslibFrontierTests.MarginCertificate.pll`. The state of the checked
realization is `(θe, v_C2, v_C1)`, and the loop gain `K = KPD KVCO` enters the state matrix only
through the charge-pump entry `KPD / C1` (`boxF`).

The loop-gain box is `K = κ K₀` with `κ ∈ [0.6, 1.4]`, #9894's declared spread (after the
±40 % illustration of Banerjee §35, pp. 310–311). The thresholds of the rows below are #9894's
choices except where a page is cited. Acquisition and the validity of the averaged model are
assumptions (#9897, #9896); nothing here is about the sampled loop.

## What is certified

* **Reading and stability** (`pll2Text_check`, `pll2_guarantee`): the closed loop read from the
  text is exponentially stable, with the Kirchhoff semantics of
  `Cslib.Electrical.Text.NetlistCert.Guarantee`, and its checked realization is `pllLTI`
  (`pll2_realization`).
* **R1 over the box** (`box_R1`, `pll2_R1`): for every fixed `κ ∈ [0.6, 1.4]` (and even for
  `κ` varying in time inside the box) the state decays at the rate `α = 15 000 s⁻¹`, by a common
  quadratic Lyapunov function at the two ends (`Cslib.LinearAlgebra.PolytopeLyapunovCert`).
  At `κ = 1` the box model is the checked realization (`boxF_nominal`), so the state of every
  zero-input trajectory of the circuit decays at that rate. Numerically (untrusted) the slowest
  pole is at `-20 457 s⁻¹`, at `κ = 0.6`.
* **R2 at the nominal gain** (`pll2_crossover`): the component values of p. 343 put every gain
  crossover of the return ratio of `GVCO` in `[9.9 kHz, 10.1 kHz]`, within 1 % of the specified
  10 kHz; the phase margin there is at least `arctan 1.15 ≈ 48.99°`, and a crossover with phase
  margin below `arctan 1.17 ≈ 49.48°` exists (`pll2_phaseMargin_lt`), so the certified nominal
  margin is in `[48.99°, 49.48°)`, against the book's `49.2°`. R2 and R3 over the box are
  `CslibFrontierTests.GainMargin.pll2_R2_R3`, and the infinite gain margin is
  `CslibFrontierTests.GainMargin.pll2_infinite_gainMargin` (#9895).
* **R4 and R6 at `κ = 0.6, 1, 1.4`** (`pll2_R4`, `pll2_R6`, `boxAt_R4_R6`): the jitter
  peaking `|H (i ω)| ≤ 3.5 dB` for all `ω`, and `|H (2 π i f)| ≤ -16 dB` for `f ≥ fPD = 50 kHz`.
  Numerically (untrusted): `3.37 dB` at `κ = 0.6`, and `-16.45 dB` at `50 kHz` for `κ = 1.4`.
  These are three points of the box, not the box.
* **R5 at the nominal gain** (`pll2_R5`): after a step of the requested output frequency by
  `|Δ| ≤ 10 MHz` from lock, `|f_VCO (t) - Δ| ≤ 1 kHz` for `t ≥ 500 µs`, for every trajectory of
  the circuit, from a certified decay envelope of the realization (`pllDecay`) at the rate
  `40 000 s⁻¹`. Numerically (untrusted) the response is within `1 kHz` after `190 µs`. A step
  band on the same realization certifies `200 µs` (`CslibFrontierTests.PLLStepBand`).

## Not certified here

R4, R6 and R5 for every `κ` of the box (#9894 milestone 2; numerically the worst cases are
`3.37 dB`, `-16.45 dB` and `465 µs`; R4 and R6 over the box are `CslibFrontierTests.PLLGainBox`,
for the rational closed loop), the requirement rows of #9678, and anything about acquisition or
the sampled loop. Step bands (#9372) for the nominal loop and the ends of the box are
`CslibFrontierTests.PLLStepBand`.
-/

set_option linter.privateModule false

@[expose] public section

namespace CslibFrontierTests.PLLBanerjee

open Set Matrix Mathlib.Tactic.Matrix Complex Cslib.LinearAlgebra
open Cslib.Electrical Cslib.Electrical.Text

/-! ### The loop, from netlist text -/

/-- Banerjee's second-order design (#9894; SNAA106C, Chapter 38, Appendix A, pp. 342–343) in
the error coordinates of #9894: the phase error `θe` (cycles) is the voltage of `CE`, the
reference frequency is the input `IREF`, `GVCO` is the VCO and the divider (`KVCO = 60 MHz/V`,
with the divider `N = 39200` as the value of `CE` in farads), `GCP` the charge pump
(`KPD = 1 mA` per cycle), and `C1`, `R2`, `C2` the loop filter of Figure 38.1 (p. 339). The
probe `fv` is the VCO frequency, `KVCO` times the tuning voltage. -/
def pll2Text : String := ".title Banerjee second-order PLL in error coordinates
IREF 0 te dc 0 ac 1
CE te 0 39200
GVCO te 0 cp 0 60meg
GCP 0 cp te 0 1m
C1 cp 0 0.145n
R2 cp n2 47.776k
C2 n2 0 0.906n
EVCO fv 0 cp 0 60meg
.probe v fv
.end
"

/-- The netlist that `pll2Text` describes. -/
abbrev pll2Parsed : ParsedNetlist where
  netlist := { nodes := 4, inputs := 1
               branches := [
                 ⟨0, 1, .currentSource 0 (some 0)⟩,
                 ⟨1, 0, .capacitor 39200⟩,
                 ⟨1, 0, .vccs 60000000 2 0⟩,
                 ⟨0, 2, .vccs (1/1000) 1 0⟩,
                 ⟨2, 0, .capacitor (29/200000000000)⟩,
                 ⟨2, 3, .resistor 47776⟩,
                 ⟨3, 0, .capacitor (453/500000000000)⟩,
                 ⟨4, 0, .vcvs 60000000 2 0⟩] }
  probes := [.voltage 4 0]
  nodeNames := ["te".toList, "cp".toList, "n2".toList, "fv".toList]
  branchNames := ["IREF".toList, "CE".toList, "GVCO".toList, "GCP".toList, "C1".toList, "R2".toList,
    "C2".toList, "EVCO".toList]

/-- **The reading of the PLL text.** -/
theorem pll2Text_parse : parse pll2Text = .ok pll2Parsed := by
  decide_parse

/-- The loop certificate of `GVCO` in `pll2Text`. -/
def pll2Loop : LoopCert where
  dec := {
    k := 3
    r := 9
    T := [[(5, 1)], [(10, 1)], [(8, 1)], [(9, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4,
    1)], [(6, 1)], [(7, 1)], [(11, 1)]]
    Tᵢ := [[(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8, 1)], [(0, 1)], [(9, 1)], [(10, 1)], [(2,
    1)], [(3, 1)], [(1, 1)], [(11, 1)]]
    U := [[(0, 1)], [(2, 1)], [(1, 1)], [(11, 1)], [(8, 1)], [(4, 1)], [(9, 1)], [(10, 1)], [(5,
    1)], [(3, 1)], [(6, 1)], [(7, 1)]]
    Uᵢ := [[(0, 1)], [(2, 1)], [(1, 1)], [(9, 1)], [(5, 1)], [(8, 1)], [(10, 1)], [(11, 1)], [(4,
    1)], [(6, 1)], [(7, 1)], [(3, 1)]]
    LE := [[(0, 1)], [(1, 1)], [(2, 1)]]
    UE := [[(0, 39200)], [(1, (453/500000000000 : ℚ))], [(2, (29/200000000000 : ℚ))]]
    LF := [[(0, 1)], [(1, 1)], [(0, (1/47776 : ℚ)), (2, 1)], [(0, (-1/47776 : ℚ)), (3, 1)], [(4,
    1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8, 1)]]
    UF := [[(0, (-47776))], [(1, (-1)), (5, 1), (6, (-1))], [(2, (-1)), (7, 1)], [(3, (-1))],
    [(4, (-1))], [(5, (-1))], [(6, (-1))], [(7, (-1))], [(8, (-1))]]
    K := [[(1, (1/47776 : ℚ)), (2, (-1/47776 : ℚ))], [], [(0, (-1/1000 : ℚ)), (1,
    (-1/47776 : ℚ)), (2, (1/47776 : ℚ))], [(1, (1/47776 : ℚ)), (2, (-1/47776 : ℚ))], [], [], [],
    [(0, (-1/1000 : ℚ))], [(2, (-60000000))]]
    A := [[0, 0, 0], [0, (-15625000000/676329 : ℚ), (15625000000/676329 : ℚ)],
    [(200000000/29 : ℚ), (6250000000/43297 : ℚ), (-6250000000/43297 : ℚ)]] }
  real := { W := [[], [(0, (-1)), (1, 1)], [], [], [], [(0, (-1))], [(1, (-1))], [], []]
            B := [[(0, (1/39200 : ℚ)), (1, (-1/39200 : ℚ))], [], []] }

/-- **The loop named by `GVCO` is accepted.** -/
theorem pll2_loop : loopText pll2Text "GVCO" pll2Loop = true := by decide +kernel

/-- The loop gain of the margin checks: the return ratio of `GVCO` (branch `2`). -/
abbrev pll2L : RatLTI 3 1 1 := pll2Loop.loopLTI pll2Parsed.netlist 2

/-! ### The closed loop: stability and realization -/

/-- The stability and realization certificate of the closed loop `pll2Text`. -/
def pll2Cert : NetlistCert where
  dec := {
    k := 3
    r := 9
    T := [[(5, 1)], [(10, 1)], [(8, 1)], [(9, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4,
    1)], [(6, 1)], [(7, 1)], [(11, 1)]]
    Tᵢ := [[(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8, 1)], [(0, 1)], [(9, 1)], [(10, 1)], [(2,
    1)], [(3, 1)], [(1, 1)], [(11, 1)]]
    U := [[(0, 1)], [(2, 1)], [(1, 1)], [(11, 1)], [(8, 1)], [(4, 1)], [(9, 1)], [(10, 1)], [(5,
    1)], [(3, 1)], [(6, 1)], [(7, 1)]]
    Uᵢ := [[(0, 1)], [(2, 1)], [(1, 1)], [(9, 1)], [(5, 1)], [(8, 1)], [(10, 1)], [(11, 1)], [(4,
    1)], [(6, 1)], [(7, 1)], [(3, 1)]]
    LE := [[(0, 1)], [(1, 1)], [(2, 1)]]
    UE := [[(0, 39200)], [(1, (453/500000000000 : ℚ))], [(2, (29/200000000000 : ℚ))]]
    LF := [[(0, 1)], [(1, 1)], [(0, (1/47776 : ℚ)), (2, 1)], [(0, (-1/47776 : ℚ)), (3, 1)], [(4,
    1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8, 1)]]
    UF := [[(0, (-47776))], [(1, (-1)), (5, 1), (6, (-1))], [(2, (-1)), (7, 1)], [(3, (-1))],
    [(4, (-1))], [(5, (-1))], [(6, (-1))], [(7, (-1))], [(8, (-1))]]
    K := [[(1, (1/47776 : ℚ)), (2, (-1/47776 : ℚ))], [(2, 60000000)], [(0, (-1/1000 : ℚ)), (1,
    (-1/47776 : ℚ)), (2, (1/47776 : ℚ))], [(1, (1/47776 : ℚ)), (2, (-1/47776 : ℚ))], [], [], [(2,
    (-60000000))], [(0, (-1/1000 : ℚ))], [(2, (-60000000))]]
    A := [[0, 0, (-75000/49 : ℚ)], [0, (-15625000000/676329 : ℚ), (15625000000/676329 : ℚ)],
    [(200000000/29 : ℚ), (6250000000/43297 : ℚ), (-6250000000/43297 : ℚ)]] }
  real := { W := [[], [(0, (-1))], [], [], [], [(0, (-1))], [], [], []]
            B := [[(0, (1/39200 : ℚ))], [], []] }
  z₀ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  P := [[(14527173/536870912 : ℚ), (11225427/17179869184 : ℚ), (-2550867/35184372088832 : ℚ)],
    [(11225427/17179869184 : ℚ), (2427753/68719476736 : ℚ), (1204159/549755813888 : ℚ)],
    [(-2550867/35184372088832 : ℚ), (1204159/549755813888 : ℚ), (4194727/1099511627776 : ℚ)]]
  lyap := ⟨⟨[[1], [(3741809/154956512 : ℚ), 1], [(-850289/317350936576 : ℚ),
    (11951450683236515/106589451145095168 : ℚ), 1]], [(14527173/536870912 : ℚ),
    (52045630441941/2662132605368926208 : ℚ),
    (53543389009569322693820197/15001131639333633961742359855104 : ℚ)]⟩,
    ⟨[[1], [(2990753/4600600872648 : ℚ), 1], [(-46973069197/28178680344969000 : ℚ),
    (-3955623779082660564051/129638868805990467588303569875 : ℚ), 1]],
    [(996432421875/996432412672 : ℚ),
    (8267785000382045126805074609375/8267784450752256935929854296064 : ℚ),
    (335252785156503097091483238758129722952375/335252771497525465888310223813741952106496 : ℚ)]⟩⟩

/-- **The closed loop read from `pll2Text` is accepted**: well formed, index one, with the
operating point `0` and a Lyapunov certificate for its reduced state matrix. -/
theorem pll2Text_check : checkText pll2Text pll2Cert = true := by decide +kernel

/-- The structural checks of `pll2Cert` for `pll2Parsed`. -/
theorem pll2_checks :
    pll2Parsed.netlist.check = true ∧
      pll2Cert.dec.check pll2Parsed.netlist.size pll2Parsed.netlist.eSparse
        pll2Parsed.netlist.fSparse = true ∧
      pll2Cert.real.check pll2Cert.dec pll2Parsed.netlist.size pll2Parsed.netlist.eSparse
        pll2Parsed.netlist.fSparse pll2Parsed.netlist.gSparse = true ∧
      isEquilibriumSparse pll2Parsed.netlist.size pll2Parsed.netlist.fSparse
        pll2Parsed.netlist.bList pll2Cert.z₀ = true := by
  decide +kernel

/-- **Stability and input/output behaviour of the closed loop** read from `pll2Text`. -/
theorem pll2_guarantee : pll2Cert.Guarantee pll2Parsed :=
  guarantee_of_checkText_of_parse pll2Text_parse pll2Text_check

/-- The checked realization of `pll2Text`, from `IREF` to `f_VCO`, as a rational model: the state
is `(θe, v_C2, v_C1)`, `B = (1 / N, 0, 0)` and `C = (0, 0, KVCO)`. -/
def pllLTI : RatLTI 3 1 1 where
  A := pll2Cert.dec.A
  B := [[1 / 39200], [0], [0]]
  C := [[0, 0, 60000000]]
  D := [[0]]

/-- The computed input, output and feedthrough rows of the realization agree with `pllLTI`. -/
theorem pll2_rows :
    eqSparse pll2Cert.real.B (sparseOfRows pllLTI.B) = true ∧
      eqSparse (SparseRealizationCert.outputRows pll2Cert.dec
        (pll2Parsed.netlist.probeSparse pll2Parsed.probes)) (sparseOfRows pllLTI.C) = true ∧
      eqSparse (pll2Cert.real.feedthroughRows pll2Cert.dec
        (pll2Parsed.netlist.probeSparse pll2Parsed.probes)) (sparseOfRows pllLTI.D) =
        true := by
  decide +kernel

/-- **The checked realization of `pll2Text` is the rational model `pllLTI`.** -/
theorem pll2_realization :
    pll2Parsed.netlist.sparseRealization pll2Cert.dec pll2Cert.real pll2Parsed.probes =
      pllLTI.toSystem := by
  simp only [Netlist.sparseRealization, RatLTI.toSystem,
    realOfSparse_eq_of_eqSparse pll2_rows.1, realOfSparse_eq_of_eqSparse pll2_rows.2.1,
    realOfSparse_eq_of_eqSparse pll2_rows.2.2, realOfSparse_sparseOfRows]
  rfl

/-! ### R1 over the loop-gain box -/

/-- The closed-loop state matrix as a function of the gain factor `κ`: `A (κ) = A₀ + κ M`, where
`M` has the single entry `KPD / C1` (row `v_C1`, column `θe`). -/
def boxF : MultiaffineRows 1 where
  terms := [⟨[], [[0, 0, (-75000/49 : ℚ)], [0, (-15625000000/676329 : ℚ),
    (15625000000/676329 : ℚ)], [0, (6250000000/43297 : ℚ), (-6250000000/43297 : ℚ)]]⟩,
    ⟨[0], [[0, 0, 0], [0, 0, 0], [(200000000/29 : ℚ), 0, 0]]⟩]

/-- The lower end of the box, `κ = 0.6`. -/
def boxLo : List ℚ := [3 / 5]

/-- The upper end of the box, `κ = 1.4`. -/
def boxHi : List ℚ := [7 / 5]

/-- The common Lyapunov matrix of the box. -/
def boxP : List (List ℚ) := [[(767019/8589934592 : ℚ), (738399/274877906944 : ℚ),
    (-782007/2199023255552 : ℚ)], [(738399/274877906944 : ℚ), (768341/4398046511104 : ℚ),
    (111577/17592186044416 : ℚ)], [(-782007/2199023255552 : ℚ), (111577/17592186044416 : ℚ),
    (230919/35184372088832 : ℚ)]]

/-- The certificate for the box: rate `15000 s⁻¹` and one witness per end. -/
def boxCert : PolytopeLyapunovCert where
  rate := 15000
  P := ⟨[[1], [(246133/8181536 : ℚ), 1], [(-260669/65452288 : ℚ),
    (306586634215/1689149887352 : ℚ), 1]], [(767019/8589934592 : ℚ),
    (211143735919/2248923491266985984 : ℚ), (122066136104315101/59431678150401425737252864 : ℚ)]⟩
  vertices := [⟨[[1], [(2358197555407/94974673932144 : ℚ), 1],
    [(478289964796373/18615036090700224 : ℚ),
    (-1127885235061438920116050865/5600673271342308999288521828 : ℚ), 1]],
    [(16456258125/62277025792 : ℚ),
    (17859289768310934308955745625/21334988463677720643841214644224 : ℚ),
    (32538344914086047722148064650448013125/301742263875540737914998716787882167631872 : ℚ)]⟩,
    ⟨[[1], [(-3406309750031/501786235580048 : ℚ), 1],
    [(-2072604568936627/295050306521068224 : ℚ),
    (-21179530149023045431320321365/85579887607305904499140337828 : ℚ), 1]],
    [(260833445625/62277025792 : ℚ),
    (272895049768194848530421995625/338161841597309354010834553012224 : ℚ),
    (118822443765210589956898507328823255625/1976017712087916943442341691596463394521088 : ℚ)]⟩]

/-- **The box certificate is accepted.** -/
theorem boxCert_check : boxCert.checkBox 3 boxF boxLo boxHi boxP = true := by decide +kernel

/-- **At `κ = 1` the box model is the checked realization** of `pll2Text`. -/
theorem boxF_nominal : boxF.evalRows 3 ![1] = pll2Cert.dec.A := by decide +kernel

/-- The box model at a rational gain factor `κ`, read over `ℝ`, is `A (κ)`. -/
theorem boxF_map_ofLists (κ : ℚ) :
    (ofLists 3 3 (boxF.evalRows 3 ![κ])).map ((↑) : ℚ → ℝ) = boxF.toMatrix 3 ![(κ : ℝ)] := by
  rw [boxF.map_ofLists_evalRows 3 ![κ]]
  congr 1
  ext j
  fin_cases j
  simp

/-- **#9894 R1 over the box.** There is one constant `M` such that, for every gain factor
`κ (t) ∈ [0.6, 1.4]`, fixed or varying in time, every solution of `ẋ = A (κ (t)) x` satisfies
`‖x t‖ ≤ M exp (-15000 t) ‖x 0‖`. -/
theorem box_R1 :
    ∃ M : ℝ, ∀ (κ : ℝ → ℝ) (x : ℝ → Fin 3 → ℝ),
      (∀ t, 0 ≤ t → 3 / 5 ≤ κ t ∧ κ t ≤ 7 / 5) → ContinuousOn x (Ici 0) →
      (∀ t, 0 ≤ t → HasDerivWithinAt x (boxF.toMatrix 3 ![κ t] *ᵥ x t) (Ici t) t) →
      ∀ t, 0 ≤ t → ‖WithLp.toLp 2 (x t)‖ ≤ M * Real.exp (-(15000 * t)) * ‖WithLp.toLp 2 (x 0)‖ := by
  obtain ⟨M, hM⟩ := PolytopeLyapunovCert.exists_norm_le_exp_of_checkBox boxCert_check
  refine ⟨M, fun κ x hκ hc hx t ht => ?_⟩
  have h := hM (fun t => ![κ t]) x (fun t ht => ?_) hc hx t ht
  · simpa [boxCert] using h
  · obtain ⟨h₁, h₂⟩ := hκ t ht
    refine ⟨fun j => ?_, fun j => ?_⟩ <;> fin_cases j <;> simp [boxLo, boxHi] <;> linarith

/-- The state matrix of the checked realization of `pll2Text` is the box model at `κ = 1`. -/
theorem pll2_A_eq : pllLTI.toSystem.A = boxF.toMatrix 3 ![1] := by
  have h := boxF_map_ofLists 1
  rw [boxF_nominal, Rat.cast_one] at h
  exact h

/-- **#9894 R1 for the circuit.** Every trajectory of the closed loop read from `pll2Text` with
zero input has its state `x t = Uᵢ₁ (z t - z₀)`, the differential coordinates of the checked
realization, decaying at the rate `15000 s⁻¹`. -/
theorem pll2_R1 :
    ∃ M : ℝ, ∀ φ i, pll2Parsed.netlist.IsTrajectoryOn 0 φ i (Ici 0) → ∀ t, 0 ≤ t →
      ‖WithLp.toLp 2 (realOfSparse pll2Cert.dec.k pll2Parsed.netlist.size pll2Cert.dec.Uᵢ *ᵥ
          (Fin.append (φ t) (i t) - realOfList pll2Parsed.netlist.size pll2Cert.z₀))‖ ≤
        M * Real.exp (-(15000 * t)) *
          ‖WithLp.toLp 2 (realOfSparse pll2Cert.dec.k pll2Parsed.netlist.size pll2Cert.dec.Uᵢ *ᵥ
            (Fin.append (φ 0) (i 0) - realOfList pll2Parsed.netlist.size pll2Cert.z₀))‖ := by
  obtain ⟨hc, hd, he, hz⟩ := pll2_checks
  obtain ⟨M, hM⟩ := box_R1
  refine ⟨M, fun φ i h t ht => ?_⟩
  have hx := ((Netlist.isTrajectoryOn_iff_sparseRealization hc hd he hz pll2Parsed.probes
    (uniqueDiffOn_Ici 0)).1 h).2
  rw [pll2_realization] at hx
  refine hM (fun _ => 1) _ (fun _ _ => by norm_num) (fun s hs => (hx s hs).continuousWithinAt)
    (fun s hs => ?_) t ht
  have h1 := (hx s hs).mono (Ici_subset_Ici.2 hs)
  rw [pll2_A_eq, Pi.zero_apply, mulVec_zero, add_zero] at h1
  exact h1

/-! ### R2 and the phase margin at the nominal gain -/

/-- Every gain crossover of the return ratio of `GVCO` lies in
`[2 · 3.1416 · 9900, 2 · 3.1415 · 10100]` rad/s, with phase margin at least `arctan 1.15`. -/
theorem pll2_nominal_margin :
    pll2L.phaseMarginGe 0 0 (1555092 / 25) (634583 / 10) 1 1 (115 / 100) = true := by
  decide +kernel

/-- **#9894 R2 at the nominal gain, to 1 %.** The return ratio `T` of `GVCO` in `pll2Text`
crosses unity gain only at frequencies `f ∈ [9.9 kHz, 10.1 kHz]`, and the phase margin there is
at least `arctan 1.15 ≈ 48.99°`. -/
theorem pll2_crossover {f : ℝ} (hf : 0 < f)
    (hc : ‖pll2Parsed.netlist.returnRatio 2 pll2Loop ((2 * Real.pi * f : ℝ) * I)‖ = 1) :
    9900 ≤ f ∧ f ≤ 10100 ∧
      Real.arctan (115 / 100) ≤
        arg (-pll2Parsed.netlist.returnRatio 2 pll2Loop ((2 * Real.pi * f : ℝ) * I)) := by
  have := Real.pi_gt_d4
  have := Real.pi_lt_d4
  rw [← LoopCert.transferFunction_loopLTI] at hc ⊢
  obtain ⟨h₁, h₂, h₃⟩ := pll2L.phaseMargin_of_phaseMarginGe pll2_nominal_margin (K := 1)
    (ω := 2 * Real.pi * f) (by norm_num) (by norm_num) (by positivity)
    (by rw [ofReal_one, one_mul]; exact hc)
  rw [ofReal_one, one_mul] at h₃
  push_cast at h₁ h₂
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  rw [show ((115 / 100 : ℚ) : ℝ) = 115 / 100 by norm_num] at h₃
  exact h₃

/-- A crossover in `[62800, 62950]` rad/s with phase below `arctan 1.17`. -/
theorem pll2_margin_refuted : pll2L.phaseMarginRefuted 0 0 62800 62950 (117 / 100) = true := by
  decide +kernel

/-- **The nominal phase margin is below `arctan 1.17 ≈ 49.48°`**: the return ratio of `GVCO`
crosses unity gain at some `f ∈ [9.99 kHz, 10.03 kHz]` with `arg (-T) < arctan 1.17`. -/
theorem pll2_phaseMargin_lt :
    ∃ f : ℝ, 9990 ≤ f ∧ f ≤ 10030 ∧
      ‖pll2Parsed.netlist.returnRatio 2 pll2Loop ((2 * Real.pi * f : ℝ) * I)‖ = 1 ∧
      arg (-pll2Parsed.netlist.returnRatio 2 pll2Loop ((2 * Real.pi * f : ℝ) * I)) <
        Real.arctan (117 / 100) := by
  have := Real.pi_gt_d4
  have := Real.pi_lt_d4
  obtain ⟨ω, h₁, h₂, hc, ha⟩ := pll2L.exists_crossover_of_phaseMarginRefuted pll2_margin_refuted
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨ω / (2 * Real.pi), ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]; push_cast at h₁; nlinarith
  · rw [div_le_iff₀ (by positivity)]; push_cast at h₂; nlinarith
  · have e : ((2 * Real.pi * (ω / (2 * Real.pi)) : ℝ) : ℂ) = (ω : ℂ) := by
      congr 1; field_simp
    rw [e, ← LoopCert.transferFunction_loopLTI]
    push_cast at ha
    exact ⟨hc, ha⟩

/-! ### R4 and R6: jitter peaking and attenuation at the reference -/

/-- The band `ω ≥ 2 · 3.1415 · 50000` rad/s, which contains `2 π f` for every `f ≥ 50 kHz`. -/
def bandPD : FreqBand := ⟨314150, none⟩

/-- Frequencies `f ≥ 50 kHz` are in `bandPD`. -/
theorem mem_bandPD {f : ℝ} (hf : 50000 ≤ f) : bandPD.Mem (2 * Real.pi * f) := by
  have := Real.pi_gt_d4
  refine ⟨?_, fun b hb => by simp [bandPD] at hb⟩
  rw [abs_of_nonneg (by positivity)]
  simp only [bandPD]
  push_cast
  nlinarith

/-- R4 for `pllLTI`: `|H|² ≤ 2.23` on all of `ω ≥ 0`, and `2.23 ≤ 10 ^ 0.35`. -/
theorem pll2_R4_check :
    pllLTI.gainLe 0 0 ⟨0, none⟩ (223 / 100) = true ∧ dbLe (223 / 100) (7 / 2) = true := by
  decide +kernel

/-- R6 for `pllLTI`: `|H|² ≤ 1/40` on `bandPD`, and `1/40 ≤ 10 ^ -1.6`. -/
theorem pll2_R6_check :
    pllLTI.gainLe 0 0 bandPD (1 / 40) = true ∧ dbLe (1 / 40) (-16) = true := by
  decide +kernel

/-- **#9894 R4 at the nominal gain.** The jitter transfer `H` from `IREF` to `f_VCO` of the
closed loop read from `pll2Text` peaks at no more than `3.5 dB`: `‖H (i ω)‖ ≤ 10 ^ (3.5 / 20)`
for every real `ω`. -/
theorem pll2_R4 (ω : ℝ) :
    ‖(pll2Parsed.netlist.sparseRealization pll2Cert.dec pll2Cert.real
        pll2Parsed.probes).transferFunction ((ω : ℂ) * I) 0 0‖ ≤
      (10 : ℝ) ^ (((7 / 2 : ℚ) : ℝ) / 20) := by
  rw [pll2_realization]
  exact pllLTI.norm_le_db_of_gainLe pll2_R4_check.1 pll2_R4_check.2
    ⟨by simp, fun b hb => by simp at hb⟩

/-- **#9894 R6 at the nominal gain.** At and above the phase-detector frequency `fPD = 50 kHz`,
`‖H (2 π i f)‖ ≤ 10 ^ (-16 / 20)`, that is at most `-16 dB`. -/
theorem pll2_R6 {f : ℝ} (hf : 50000 ≤ f) :
    ‖(pll2Parsed.netlist.sparseRealization pll2Cert.dec pll2Cert.real
        pll2Parsed.probes).transferFunction (((2 * Real.pi * f : ℝ) : ℂ) * I) 0 0‖ ≤
      (10 : ℝ) ^ (((-16 : ℚ) : ℝ) / 20) := by
  rw [pll2_realization]
  exact pllLTI.norm_le_db_of_gainLe pll2_R6_check.1 pll2_R6_check.2 (mem_bandPD hf)

/-- The closed loop at the gain factor `κ` of the box, with the input and output of `pllLTI`. -/
def boxAt (κ : ℚ) : RatLTI 3 1 1 where
  A := boxF.evalRows 3 ![κ]
  B := pllLTI.B
  C := pllLTI.C
  D := pllLTI.D

/-- **R4 and R6 at both ends of the box**, `κ = 0.6` and `κ = 1.4`: `|H|² ≤ 2.23 ≤ 10 ^ 0.35`
for all `ω`, and `|H|² ≤ 1/40 ≤ 10 ^ -1.6` on `bandPD`. -/
theorem boxAt_R4_R6 :
    (boxAt (3 / 5)).gainLe 0 0 ⟨0, none⟩ (223 / 100) = true ∧
      (boxAt (7 / 5)).gainLe 0 0 ⟨0, none⟩ (223 / 100) = true ∧
      (boxAt (3 / 5)).gainLe 0 0 bandPD (1 / 40) = true ∧
      (boxAt (7 / 5)).gainLe 0 0 bandPD (1 / 40) = true := by
  decide +kernel

/-! ### R5: linear lock time

A step `Δ` of the requested frequency from lock moves the steady state of the realization by
`Δ v`, `v = (0, 1 / KVCO, 1 / KVCO)` (`A v + B = 0` for every gain of the box, and `C v = 1`).
The deviation `x - Δ v` then solves `ẋ = A x`, and a decay certificate bounds the frequency error
`C x - Δ` by an exponential envelope (`step_sq_le`, `step_abs_le`). -/

/-- **Frequency error after a step, from decay inequalities.** For a single-input,
single-output system with `A v + B = 0` and `C v = 1`, a solution with constant input `Δ` that
starts at `0` has `(C x t - Δ)² ≤ γ hi exp (-2 α t) Δ² ‖v‖²`. -/
theorem step_sq_le {n : ℕ} {S : LTISystem (Fin n) (Fin 1) (Fin 1)}
    {P : Matrix (Fin n) (Fin n) ℝ} {k : DecayConstants} {τ : ℚ}
    (hD : DecayInequalities S P k τ) {v : Fin n → ℝ} (hv : S.A *ᵥ v + S.B *ᵥ ![1] = 0)
    (hCv : S.C *ᵥ v = ![1]) {Δ : ℝ} {x : ℝ → Fin n → ℝ}
    (hx : S.IsSolutionOn (fun _ => ![Δ]) x (Ici 0)) (h0 : x 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    ((S.C *ᵥ x t) 0 - Δ) ^ 2 ≤
      k.γ * k.hi * Real.exp (-(2 * k.α) * t) * (Δ ^ 2 * (v ⬝ᵥ v)) := by
  set y : ℝ → Fin n → ℝ := fun s => x s - Δ • v with hydef
  have hB : S.B *ᵥ ![Δ] = Δ • (S.B *ᵥ ![1]) := by
    rw [← mulVec_smul]
    congr 1
    ext j
    fin_cases j
    simp
  have hAv : S.A *ᵥ v = -(S.B *ᵥ ![1]) := eq_neg_of_add_eq_zero_left hv
  have hy : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt y (S.A *ᵥ y s) (Ici 0) s := by
    intro s hs
    convert (hx s hs).sub_const (Δ • v) using 1
    simp only [hydef, mulVec_sub, mulVec_smul, hAv, hB, smul_neg, sub_neg_eq_add]
  have h := hD.output_dotProduct_le hy ht
  have hyt : (S.C *ᵥ y t) 0 = (S.C *ᵥ x t) 0 - Δ := by
    simp [hydef, mulVec_sub, mulVec_smul, hCv]
  have hy0 : y 0 ⬝ᵥ y 0 = Δ ^ 2 * (v ⬝ᵥ v) := by
    simp only [hydef, h0, zero_sub, neg_dotProduct, dotProduct_neg, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring
  have hl : S.C *ᵥ y t ⬝ᵥ S.C *ᵥ y t = ((S.C *ᵥ x t) 0 - Δ) ^ 2 := by
    rw [← hyt]
    simp [dotProduct, sq]
  rw [hl, hy0] at h
  exact h

/-- **Settling after a step, from a rational check.** Under the hypotheses of `step_sq_le`, if
`‖v‖² = vv`, `|Δ| ≤ D` and `γ hi vv D² ≤ ε² Real.expLower N (2 α T)`, then `|C x t - Δ| ≤ ε` for all
`t ≥ T`. -/
theorem step_abs_le {n : ℕ} {S : LTISystem (Fin n) (Fin 1) (Fin 1)}
    {P : Matrix (Fin n) (Fin n) ℝ} {k : DecayConstants} {τ : ℚ}
    (hD : DecayInequalities S P k τ) {v : Fin n → ℝ} (hv : S.A *ᵥ v + S.B *ᵥ ![1] = 0)
    (hCv : S.C *ᵥ v = ![1]) {vv D ε T : ℚ} {N : ℕ} (hvv : v ⬝ᵥ v = vv) (hT : 0 ≤ T)
    (hε : 0 ≤ ε) (hs : k.γ * k.hi * vv * D ^ 2 ≤ ε ^ 2 * Real.expLower N (2 * k.α * T))
    {Δ : ℝ} (hΔ : |Δ| ≤ D) {x : ℝ → Fin n → ℝ}
    (hx : S.IsSolutionOn (fun _ => ![Δ]) x (Ici 0)) (h0 : x 0 = 0) {t : ℝ} (ht : T ≤ t) :
    |(S.C *ᵥ x t) 0 - Δ| ≤ ε := by
  have hT' : (0 : ℝ) ≤ T := by exact_mod_cast hT
  have h := step_sq_le hD hv hCv hx h0 (hT'.trans ht)
  have hα : (0 : ℝ) ≤ k.α := by exact_mod_cast hD.α_pos.le
  have hγ : (0 : ℝ) ≤ k.γ := by exact_mod_cast hD.γ_nonneg
  have hhi : (0 : ℝ) ≤ k.hi := by exact_mod_cast (hD.lo_pos.le.trans hD.lo_le_hi)
  have hvv0 : (0 : ℝ) ≤ vv := by rw [← hvv]; simpa using dotProduct_self_star_nonneg v
  have hs' : (k.γ : ℝ) * k.hi * vv * D ^ 2 ≤ ε ^ 2 * Real.expLower N (2 * k.α * T) := by
    exact_mod_cast hs
  have hL : (Real.expLower N (2 * k.α * T) : ℝ) ≤ Real.exp (2 * k.α * t) := by
    refine (Real.expLower_le_exp N
      (mul_nonneg (mul_nonneg (by norm_num) hD.α_pos.le) hT)).trans (Real.exp_le_exp.2 ?_)
    push_cast
    nlinarith
  set E := Real.exp (-(2 * k.α) * t)
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hE : (Real.expLower N (2 * k.α * T) : ℝ) * E ≤ 1 := by
    calc _ ≤ Real.exp (2 * k.α * t) * E := mul_le_mul_of_nonneg_right hL hE0
      _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hΔ2 : Δ ^ 2 ≤ (D : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hΔ 2
  have key : ((S.C *ᵥ x t) 0 - Δ) ^ 2 ≤ (ε : ℝ) ^ 2 := by
    rw [hvv] at h
    calc _ ≤ k.γ * k.hi * E * (Δ ^ 2 * vv) := h
      _ ≤ k.γ * k.hi * E * (D ^ 2 * vv) := by gcongr
      _ = (k.γ * k.hi * vv * D ^ 2) * E := by ring
      _ ≤ (ε ^ 2 * Real.expLower N (2 * k.α * T)) * E := mul_le_mul_of_nonneg_right hs' hE0
      _ = ε ^ 2 * (Real.expLower N (2 * k.α * T) * E) := by ring
      _ ≤ ε ^ 2 * 1 := by gcongr
      _ = ε ^ 2 := mul_one _
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by exact_mod_cast hε) two_ne_zero).1
    (by rwa [sq_abs])

/-- The steady-state direction of a unit step: `v = (0, 1 / KVCO, 1 / KVCO)`. -/
noncomputable def stepDir : Fin 3 → ℝ := ![0, 1 / 60000000, 1 / 60000000]

/-- `‖v‖² = 2 / KVCO²`. -/
theorem stepDir_dot : stepDir ⬝ᵥ stepDir = ((2 / 3600000000000000 : ℚ) : ℝ) := by
  simp [stepDir, dotProduct, Fin.sum_univ_three]
  norm_num

/-- A decay certificate of `pllLTI` at the rate `40000 s⁻¹`. -/
def pllDecay : DecayCert where
  α := 40000
  lo := 1110
  hi := 90000000
  γ := 3040000000000
  β := (117/2000 : ℚ)
  P := [[88909824, 2946168, -515677], [2946168, (449909/4 : ℚ), (-864805/64 : ℚ)], [-515677,
    (-864805/64 : ℚ), (646581/128 : ℚ)]]
  decayW := ⟨[[1], [(-1935797/28856704 : ℚ), 1], [(7708431457/36763440896 : ℚ),
    (55508563023215487/1109285228650637687810 : ℚ), 1]], [(8320000/29 : ℚ),
    (7074523141904577090625/70747768378608 : ℚ),
    (21195407441894888486945455577750/211984407195136862140491 : ℚ)]⟩
  loW := ⟨[[1], [(163676/4939373 : ℚ), 1], [(-515677/88908714 : ℚ),
    (1130258246463/4343513226640 : ℚ), 1]], [88908714, (271469576665/19757492 : ℚ),
    (50201380348113563/2501863618544640 : ℚ)]⟩
  hiW := ⟨[[1], [(-7221/2672 : ℚ), 1], [(515677/1090176 : ℚ), (15039236903/875620726640 : ℚ),
    1]], [1090176, (54726295415/668 : ℚ), (256441686897382182021163/2858026051752960 : ℚ)]⟩
  outputW := ⟨[[1], [(4233/127744 : ℚ), 1], [(-515677/88909824 : ℚ), (456709961/1897164680 : ℚ),
    1]], [270285864960000000000, (22528830575000000000/499 : ℚ),
    (195803524732633250000000/4126333179 : ℚ)]⟩
  inputW := ⟨[[1]], [(15369/24010000 : ℚ)]⟩

/-- **The decay certificate is accepted** for `pllLTI`. -/
theorem pllDecay_check : pllDecay.check pllLTI = true := by decide +kernel

/-- The rational settling check at `500 µs`, for steps up to `10 MHz` and a tolerance of
`1 kHz`. -/
theorem pllDecay_settles :
    pllDecay.γ * pllDecay.hi * (2 / 3600000000000000) * (10 ^ 7) ^ 2 ≤
      1000 ^ 2 * Real.expLower 41 (2 * pllDecay.α * (5 / 10000)) := by
  decide +kernel

/-- The steady state of a unit step for `pllLTI`: `A v + B = 0` and `C v = 1`. -/
theorem pll_steady :
    pllLTI.toSystem.A *ᵥ stepDir + pllLTI.toSystem.B *ᵥ ![1] = 0 ∧
      pllLTI.toSystem.C *ᵥ stepDir = ![1] := by
  constructor <;> ext j <;> fin_cases j <;>
    simp [RatLTI.toSystem, pllLTI, pll2Cert, stepDir, mulVec, dotProduct, Fin.sum_univ_three,
      ofLists_apply, ofList_apply] <;> norm_num

/-- **#9894 R5 at the nominal gain: linear lock time.** For every trajectory of the closed loop
read from `pll2Text` that starts locked (its differential state is that of the operating point)
and whose requested output frequency `IREF` steps by `Δ` with `|Δ| ≤ 10 MHz` at time `0`, the VCO
frequency `f_VCO`, the potential of the probed node `fv` (`φ t 3`), is within `1 kHz` of the new
frequency from `500 µs` on. Frequencies are deviations from the frequency before the step. -/
theorem pll2_R5 {Δ : ℝ} (hΔ : |Δ| ≤ 10 ^ 7) {φ : ℝ → Fin 4 → ℝ} {i : ℝ → Fin 8 → ℝ}
    (h : pll2Parsed.netlist.IsTrajectoryOn (fun _ => ![Δ]) φ i (Ici 0))
    (h₀ : realOfSparse pll2Cert.dec.k pll2Parsed.netlist.size pll2Cert.dec.Uᵢ *ᵥ
      (Fin.append (φ 0) (i 0) - realOfList pll2Parsed.netlist.size pll2Cert.z₀) = 0)
    {t : ℝ} (ht : 5 / 10000 ≤ t) :
    |φ t 3 - Δ| ≤ 1000 := by
  obtain ⟨hc, hd, he, hz⟩ := pll2_checks
  have ht0 : (0 : ℝ) ≤ t := le_trans (by norm_num) ht
  have hsol := ((Netlist.isTrajectoryOn_iff_sparseRealization hc hd he hz pll2Parsed.probes
    (uniqueDiffOn_Ici 0)).1 h).2
  have hout := congrFun (h.probe_sub_eq_sparse hc hd he hz pll2Parsed.probes
    (uniqueDiffOn_Ici 0) (show t ∈ Ici (0 : ℝ) from ht0)) 0
  rw [Pi.add_apply] at hout
  rw [pll2_realization] at hsol hout
  have hD0 : pllLTI.toSystem.D = 0 := pllLTI.toSystem_D (by decide +kernel)
  rw [hD0, zero_mulVec, Pi.zero_apply, add_zero] at hout
  have hst := step_abs_le (T := 5 / 10000) (D := 10 ^ 7) (t := t)
    (DecayCert.decayInequalities pllDecay_check) pll_steady.1
    pll_steady.2 stepDir_dot (by norm_num) (by norm_num) pllDecay_settles
    (by norm_num; linarith) hsol h₀ (by norm_num; linarith)
  rw [show ((1000 : ℚ) : ℝ) = 1000 by norm_num] at hst
  convert hst using 3
  refine Eq.trans ?_ hout
  simp [pll2Parsed, pll2Cert, Probe.eval, potential, realOfList, Netlist.size]

/-! ### R5 over the box: a certified lock time of `1 ms` -/

/-- A decay certificate of `pllLTI` with the common Lyapunov matrix `boxP` of the box, at its rate
`15000 s⁻¹`. Its bounds `lo 1 ⪯ P ⪯ hi 1`, `Cᵀ C ⪯ γ P` and `Bᵀ P B ⪯ β` do not involve the state
matrix, and `boxCert` gives the decay inequality for every `κ` of the box (`box_decay`). -/
def boxDecay : DecayCert where
  α := 15000
  lo := (49/25000000000 : ℚ)
  hi := (179/2000000 : ℚ)
  γ := 1760000000000000000000000
  β := (587/10000000000000000 : ℚ)
  P := boxP
  decayW := ⟨[[1], [(-3930365847343/800166690336144 : ℚ), 1],
    [(-797157302070127/156832671305884224 : ℚ),
    (-3132976687488057605735311115/53341302254723811855896679828 : ℚ), 1]],
    [(138644851875/62277025792 : ℚ),
    (56697812770752351037305144375/59916138343497845775779294609408 : ℚ),
    (2202330079211550593370370943156944039375/8621459164258100611770725319318453004271616 : ℚ)]⟩
  loW := ⟨[[1], [(36054638671875/1198440880825312 : ℚ), 1],
    [(-38183935546875/9587527046602496 : ℚ),
    (2192860575871957165673828125/11829032056724867869344803752 : ℚ), 1]],
    [(37451277525791/419430400000000000 : ℚ),
    (1478629007090608483668100469/16085201216669214153113600000000000 : ℚ),
    (564243412447411495249940959977556261747/
      20322122330787569747502853224951237836800000000000 : ℚ)]⟩
  hiW := ⟨[[1], [(-11537484375/890072992 : ℚ), 1], [(12218859375/7120583936 : ℚ),
    (140780931005657453125/1666898249663061281512 : ℚ), 1]], [(27814781/134217728000000 : ℚ),
    (208362281207882660189/3822834391692869632000000 : ℚ),
    (81095140396263113050257668688750337/916387003911998876587249847238656000000 : ℚ)]⟩
  outputW := ⟨[[1], [(246133/8181536 : ℚ), 1], [(-260669/65452288 : ℚ),
    (306586634215/1689149887352 : ℚ), 1]], [(20115873813629150390625/128 : ℚ),
    (503405895040035247802734375/3046506496 : ℚ),
    (13148161800942497043157958984375/885601016140005376 : ℚ)]⟩
  inputW := ⟨[[1]], [(1904222965861/3222567649280000000000000000 : ℚ)]⟩

/-- **The box decay certificate is accepted** for `pllLTI`. -/
theorem boxDecay_check : boxDecay.check pllLTI = true := by decide +kernel

/-- The closed loop at the real gain factor `κ`: the box model `A (κ)` with the input and output
of `pllLTI`. -/
noncomputable def boxSystem (κ : ℝ) : LTISystem (Fin 3) (Fin 1) (Fin 1) :=
  { pllLTI.toSystem with A := boxF.toMatrix 3 ![κ] }

/-- At a rational gain factor, the closed loop `boxAt κ` is the box model `boxSystem κ`. -/
theorem boxAt_toSystem (κ : ℚ) : (boxAt κ).toSystem = boxSystem κ := by
  rw [boxSystem, ← boxF_map_ofLists]
  rfl

/-- **Decay inequalities for every gain of the box**, with the constants of `boxDecay`. -/
theorem box_decay {κ : ℝ} (h₁ : 3 / 5 ≤ κ) (h₂ : κ ≤ 7 / 5) :
    DecayInequalities (boxSystem κ) ((ofLists 3 3 boxP).map ((↑) : ℚ → ℝ))
      boxDecay.toDecayConstants (rowsTrace 1 (rowsCongr 3 1 pllLTI.B boxDecay.P)) := by
  have h := DecayCert.decayInequalities boxDecay_check
  have hb := PolytopeLyapunovCert.posSemidef_of_checkBox boxCert_check (θ := ![κ])
    ⟨fun j => by fin_cases j; simpa [boxLo] using h₁,
      fun j => by fin_cases j; simpa [boxHi] using h₂⟩
  exact ⟨h.α_pos, h.lo_pos, h.lo_le_hi, h.γ_nonneg, h.β_nonneg, hb, h.lo_le, h.le_hi, h.output,
    h.input, h.trace_eq⟩

/-- The steady state of a unit step for every gain: `A (κ) v + B = 0` and `C v = 1`. -/
theorem box_steady (κ : ℝ) :
    (boxSystem κ).A *ᵥ stepDir + (boxSystem κ).B *ᵥ ![1] = 0 ∧
      (boxSystem κ).C *ᵥ stepDir = ![1] := by
  constructor <;> ext j <;> fin_cases j <;>
    simp [boxSystem, boxF, RatLTI.toSystem, pllLTI, stepDir, MultiaffineRows.toMatrix, mulVec,
      dotProduct, Fin.sum_univ_three, ofLists_apply, ofList_apply] <;> norm_num

/-- The rational settling check at `1 ms` with the box constants. -/
theorem boxDecay_settles :
    boxDecay.γ * boxDecay.hi * (2 / 3600000000000000) * (10 ^ 7) ^ 2 ≤
      1000 ^ 2 * Real.expLower 60 (2 * boxDecay.α * (1 / 1000)) := by
  decide +kernel

/-- **#9894 R5 over the box, with `1 ms` in place of `500 µs`.** For every gain factor
`κ ∈ [0.6, 1.4]`, every solution of the closed-loop model `ẋ = A (κ) x + B Δ` that starts locked
(`x 0 = 0`) after a step `|Δ| ≤ 10 MHz` has its VCO frequency `C x` within `1 kHz` of `Δ` from
`1 ms` on. The `500 µs` of #9894 is not certified over the box: the common envelope is too
conservative (numerically, untrusted, the slowest case `κ = 0.6` settles in `465 µs`). -/
theorem box_R5 {κ : ℝ} (h₁ : 3 / 5 ≤ κ) (h₂ : κ ≤ 7 / 5) {Δ : ℝ} (hΔ : |Δ| ≤ 10 ^ 7)
    {x : ℝ → Fin 3 → ℝ} (hx : (boxSystem κ).IsSolutionOn (fun _ => ![Δ]) x (Ici 0))
    (h0 : x 0 = 0) {t : ℝ} (ht : 1 / 1000 ≤ t) :
    |((boxSystem κ).C *ᵥ x t) 0 - Δ| ≤ 1000 := by
  have h := step_abs_le (T := 1 / 1000) (D := 10 ^ 7) (t := t) (box_decay h₁ h₂)
    (box_steady κ).1 (box_steady κ).2 stepDir_dot (by norm_num) (by norm_num) boxDecay_settles
    (by norm_num; linarith) hx h0 (by norm_num; linarith)
  rwa [show ((1000 : ℚ) : ℝ) = 1000 by norm_num] at h

end CslibFrontierTests.PLLBanerjee
