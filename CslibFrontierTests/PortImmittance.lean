/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Control.Except
import CslibFrontier.Languages.Electrical.NetlistCertificate
import CslibFrontier.Languages.Electrical.PortImmittance
import CslibFrontier.Languages.Electrical.SeriesBranch

/-! # Impedance and admittance bounds of one-ports on frequency bands, and their composition

Clients of `CslibFrontier.Languages.Electrical.PortImmittance` (#9014 milestone 2). Every check is
closed by `decide +kernel`.

## A decoupling capacitor

The `10 µF` part of the AM62Px power-delivery network of `CslibFrontierTests.AM62PxPDN`: ESR
`10 mΩ`, inductance `2.5 nH` (ESL plus loop inductance) and `9 µF` (derated), the library branch
model `Cslib.Electrical.seriesRLC`. Its self-resonance is at `ω₀ = 1 / √(L C) = 6.67 · 10⁶ rad/s`
(about `1.06 MHz`).

* `cap_capacitive`: on `[10³, 6.6 · 10⁶] rad/s` the impedance has resistance exactly `10 mΩ` and
  is capacitive, `X ≤ 0`.
* `cap_inductive`: on `[6.7 · 10⁶, ∞) rad/s` the resistance is `10 mΩ` and it is inductive,
  `X ≥ 0`, and `|Z| ≥ 10 mΩ`.
* `cap_admittance`: on the second band the admittance has `G ≥ 0`, `B ≤ 0` and `|Y| ≤ 100 S`.
* `cap_not_inductive`: the claim "inductive on `[6 · 10⁶, 7 · 10⁶]`" has a violation witness,
  a rational `ω` of that band where `X < 0`.

## A ladder from netlist text: composed against direct bounds

`ladderText`: a two-section RC ladder (`R1 = R2 = 100 Ω`, `C1 = C2 = 10 nF`) loaded by
`RL = 1 kΩ`, driven at its input by the port source `V1`. Its input impedance is

  `Z = R1 + 1 / (s C1 + 1 / (R2 + 1 / (s C2 + 1 / RL)))`.

* **Direct** (`ladder_direct`): the band checks of the driving-point impedance of the checked
  realization of the text, on `[0, 10⁵]`, `[10⁵, 10⁶]` and `[10⁶, 10⁷] rad/s`.
* **Composed** (`ladder_composed`): bounds computed from bounds of the five elements alone, by
  `ImmittanceBounds.add` and `ImmittanceBounds.inv` along the ladder (`ladderBounds`), and moved to
  the netlist through `ladderZ.sameAs`: the element algebra gives the realization's impedance.
* The composed bounds hold but are looser, because interval arithmetic forgets that both
  capacitors see the same `ω`. The composed bounds (`ladderBounds`, evaluated exactly), rounded
  outward to `0.1 Ω`:

| band (rad/s) | | direct | composed |
|---|---|---|---|
| `[0, 10⁵]` | `R` | `[329, 1201]` | `[123.6, 3557.2]` |
| | `X` | `[-540, 0]` | `[-3457.2, 0]` |
| | `|Z|` | `[538, 1201]` | `[185.7, 3557.2]` |
| `[10⁵, 10⁶]` | `R` | `[121, 330]` | `[100.2, 1093.3]` |
| | `X` | `[-426, -61]` | `[-993.3, -2.7]` |
| | `|Z|` | `[135, 539]` | `[100.2, 1093.3]` |
| `[10⁶, 10⁷]` | `R` | `[100, 122]` | `[100.2, 199.5]` |
| | `X` | `[-62, -9]` | `[-99.8, -0.8]` |
| | `|Z|` | `[101, 136]` | `[100.2, 199.8]` |

  On the third band the composed lower bound on `R` is better than the direct one, which was
  rounded down to `100`.
* `ladder_not_le`: `|Z| ≤ 1100 Ω` on `[0, 10⁵]` is refuted by a witness (at DC, `|Z| = 1200 Ω`).

## Kernel cost

The file takes about 4 s with one thread; no single check takes more than 1 s.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PortImmittance

open Complex Cslib.LinearAlgebra Cslib.Electrical Cslib.Electrical.Text

/-! ### A decoupling capacitor -/

/-- The `10 µF` decoupling part of the AM62Px network as a series R–L–C branch. -/
def capLTI : RatLTI 2 1 1 := seriesRLC (1 / 100) (1 / 400000000) (9 / 1000000)

/-- Below the self-resonance. -/
def capBelow : FreqBand := ⟨1000, some 6600000⟩

/-- Above the self-resonance. -/
def capAbove : FreqBand := ⟨6700000, none⟩

theorem cap_checks :
    poleFreeOn capLTI capBelow = true ∧ poleFreeOn capLTI capAbove = true ∧
      capLTI.resolventOk = true ∧
      (portAdmittance capLTI)⁻¹.checkOn capBelow
        { reLo := some (1 / 100), reHi := some (1 / 100), imHi := some 0 } = true ∧
      (portAdmittance capLTI)⁻¹.checkOn capAbove
        { reLo := some (1 / 100), reHi := some (1 / 100), imLo := some 0,
          absLo := some (1 / 100) } = true ∧
      (portAdmittance capLTI).checkOn capAbove
        { reLo := some 0, imHi := some 0, absHi := some 100 } = true := by
  decide +kernel

/-- **Capacitive below its self-resonance**: on `[10³, 6.6 · 10⁶] rad/s` the impedance of the
part has resistance `10 mΩ` and reactance `X ≤ 0`. -/
theorem cap_capacitive {ω : ℝ} (h0 : 0 ≤ ω) (hω : capBelow.Mem ω) :
    (drivingPointImpedance capLTI.toSystem (ω * I)).re = 1 / 100 ∧
      (drivingPointImpedance capLTI.toSystem (ω * I)).im ≤ 0 := by
  obtain ⟨hB, -, -, hZ, -⟩ := cap_checks
  obtain ⟨h1, h2, -, h4, -⟩ := drivingPointImpedance_holds hB hZ h0 hω
  exact ⟨le_antisymm (by simpa using h2 _ rfl) (by simpa using h1 _ rfl), by simpa using h4 _ rfl⟩

/-- **Inductive above its self-resonance**: on `[6.7 · 10⁶, ∞) rad/s` the resistance is
`10 mΩ`, `X ≥ 0`, and `|Z| ≥ 10 mΩ`. -/
theorem cap_inductive {ω : ℝ} (h0 : 0 ≤ ω) (hω : capAbove.Mem ω) :
    (drivingPointImpedance capLTI.toSystem (ω * I)).re = 1 / 100 ∧
      0 ≤ (drivingPointImpedance capLTI.toSystem (ω * I)).im ∧
      1 / 100 ≤ ‖drivingPointImpedance capLTI.toSystem (ω * I)‖ := by
  obtain ⟨-, hA, -, -, hZ, -⟩ := cap_checks
  obtain ⟨h1, h2, h3, -, h5, -⟩ := drivingPointImpedance_holds hA hZ h0 hω
  exact ⟨le_antisymm (by simpa using h2 _ rfl) (by simpa using h1 _ rfl), by simpa using h3 _ rfl,
    by simpa using h5 _ rfl⟩

/-- The admittance above the self-resonance: conductance `G ≥ 0`, susceptance `B ≤ 0` and
`|Y| ≤ 100 S`. -/
theorem cap_admittance {ω : ℝ} (h0 : 0 ≤ ω) (hω : capAbove.Mem ω) :
    0 ≤ (drivingPointAdmittance capLTI.toSystem (ω * I)).re ∧
      (drivingPointAdmittance capLTI.toSystem (ω * I)).im ≤ 0 ∧
      ‖drivingPointAdmittance capLTI.toSystem (ω * I)‖ ≤ 100 := by
  obtain ⟨-, -, hc, -, -, hY⟩ := cap_checks
  obtain ⟨h1, -, -, h4, -, h6⟩ := drivingPointAdmittance_holds hc hY h0 hω
  exact ⟨by simpa using h1 _ rfl, by simpa using h4 _ rfl, by simpa using h6 _ rfl⟩

/-- A band straddling the self-resonance. -/
def capAcross : FreqBand := ⟨6000000, some 7000000⟩

/-- **Not inductive across the resonance**: the verdict of "inductive on `[6 · 10⁶, 7 · 10⁶]`" is a
violation witness, a rational `ω` of that band with `X < 0`. -/
theorem cap_not_inductive : ∃ ω : ℝ, 0 ≤ ω ∧ capAcross.Mem ω ∧
    (drivingPointImpedance capLTI.toSystem (ω * I)).im < 0 := by
  have hG : poleFreeOn capLTI capAcross = true := by decide +kernel
  have h := (portAdmittance capLTI)⁻¹.verdict_holds capAcross { imLo := some 0 }
  generalize hv : (portAdmittance capLTI)⁻¹.verdict capAcross { imLo := some 0 } = v at h
  cases v with
  | proved => exact absurd hv (by decide +kernel)
  | inconclusive => exact absurd hv (by decide +kernel)
  | violated w =>
    obtain ⟨hB, -, hno⟩ := h
    have hw0 : (0 : ℝ) ≤ w := by
      by_contra hn
      exact hno fun h => absurd h hn
    refine ⟨w, hw0, hB, ?_⟩
    obtain ⟨hc, hs⟩ := charCoeffs_ne_zero_of_poleFreeOn hG hB
    rw [drivingPointImpedance_eq hc hs]
    by_contra hn
    refine hno fun _ => ⟨by simp, by simp, fun a ha => ?_, by simp, by simp, by simp⟩
    simp only [Option.mem_def, Option.some.injEq] at ha
    subst ha
    simpa using not_lt.1 hn

/-! ### A ladder from netlist text -/

/-- A two-section RC ladder loaded by `1 kΩ`; the port is `V1` with the probe `.probe i V1`. -/
def ladderText : String := ".title RC ladder, two sections, port at the input
* Port: V1 drives the input node, .probe i V1 is the port current.
V1 in 0 dc 0 ac 1
R1 in n1 100
C1 n1 0 10n
R2 n1 n2 100
C2 n2 0 10n
RL n2 0 1k
.probe i V1
.end
"

/-- The netlist that `ladderText` describes. -/
abbrev ladderParsed : ParsedNetlist where
  netlist := { nodes := 3, inputs := 1
               branches := [
                 ⟨1, 0, .voltageSource 0 (some 0)⟩,
                 ⟨1, 2, .resistor 100⟩,
                 ⟨2, 0, .capacitor (1/100000000)⟩,
                 ⟨2, 3, .resistor 100⟩,
                 ⟨3, 0, .capacitor (1/100000000)⟩,
                 ⟨3, 0, .resistor 1000⟩] }
  probes := [.current 0]
  nodeNames := ["in".toList, "n1".toList, "n2".toList]
  branchNames := ["V1".toList, "R1".toList, "C1".toList, "R2".toList, "C2".toList, "RL".toList]

/-- **The reading of `ladderText`.** -/
theorem ladderText_parse : parse ladderText = .ok ladderParsed :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- The certificate of `ladderText`. -/
def ladderCert : NetlistCert where
  dec := {
    k := 2
    r := 7
    T := [[(5, 1)], [(7, 1)], [(8, 1)], [(6, 1)], [(0, 1)], [(1, 1)], [(4, 1)], [(2, 1)], [(3, 1)]]
    Tᵢ := [[(4, 1)], [(5, 1)], [(7, 1)], [(8, 1)], [(6, 1)], [(0, 1)], [(3, 1)], [(1, 1)], [(2, 1)]]
    U := [[(8, 1)], [(0, 1)], [(1, 1)], [(4, 1)], [(6, 1)], [(5, 1)], [(3, 1)], [(7, 1)], [(2, 1)]]
    Uᵢ := [[(1, 1)], [(2, 1)], [(8, 1)], [(6, 1)], [(3, 1)], [(5, 1)], [(4, 1)], [(7, 1)], [(0, 1)]]
    LE := [[(0, 1)], [(1, 1)]]
    UE := [[(0, (1/100000000 : ℚ))], [(1, (1/100000000 : ℚ))]]
    LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(1, (1/100 : ℚ)), (3, 1)], [(4, 1)], [(0,
    (1/1000 : ℚ)), (1, (-1/100 : ℚ)), (5, 1)], [(6, 1)]]
    UF := [[(0, (-1000))], [(1, (-100))], [(2, (-1)), (4, (-1))], [(3, (-1)), (4, 1)], [(4,
    (-100)), (6, 1)], [(5, (-1))], [(6, (-1))]]
    K := [[(1, (-1/1000 : ℚ))], [(0, (-1/100 : ℚ)), (1, (1/100 : ℚ))], [(0, (-1/100 : ℚ))], [(0,
    (1/50 : ℚ)), (1, (-1/100 : ℚ))], [(0, (1/100 : ℚ))], [(0, (-1/100 : ℚ)), (1, (11/1000 : ℚ))],
    []]
    A := [[-2000000, 1000000], [1000000, -1100000]] }
  real := { W := [[], [], [(0, (1/100 : ℚ))], [(0, (-1/100 : ℚ))], [(0, (-1/100 : ℚ))], [], [(0,
    (-1))]]
            B := [[(0, 1000000)], []] }
  z₀ := [0, 0, 0, 0, 0, 0, 0, 0, 0]
  P := [[(16126171/35184372088832 : ℚ), (14660155/35184372088832 : ℚ)],
    [(14660155/35184372088832 : ℚ), (14660155/17592186044416 : ℚ)]]
  lyap := ⟨⟨[[1], [(14660155/16126171 : ℚ), 1]], [(16126171/35184372088832 : ℚ),
    (257904188208985/567389200832132022272 : ℚ)]⟩,
    ⟨[[1], [(-1/70368748 : ℚ), 1]], [(274877921875/274877906944 : ℚ),
    (77371256462695484375/77371256658039144448 : ℚ)]⟩⟩

/-- **The certificate is accepted against the text**: the ladder with its port shorted is
exponentially stable, with the checked realization `ladderParsed.netlist.sparseRealization`. -/
theorem ladderText_check : checkText ladderText ladderCert = true := by decide +kernel

/-- The checked realization of `ladderText` as a rational model. -/
def ladderLTI : RatLTI 2 1 1 where
  A := ladderCert.dec.A
  B := [[1000000], [0]]
  C := [[1 / 100, 0]]
  D := [[-1 / 100]]

/-- The computed input, output and feedthrough rows of the realization of `ladderText` agree
with `ladderLTI`. -/
theorem ladder_rows :
    eqSparse ladderCert.real.B (sparseOfRows ladderLTI.B) = true ∧
      eqSparse (SparseRealizationCert.outputRows ladderCert.dec
        (ladderParsed.netlist.probeSparse ladderParsed.probes)) (sparseOfRows ladderLTI.C) = true ∧
      eqSparse (ladderCert.real.feedthroughRows ladderCert.dec
        (ladderParsed.netlist.probeSparse ladderParsed.probes)) (sparseOfRows ladderLTI.D) =
        true := by
  decide +kernel

/-- **The checked realization of `ladderText` is the rational model `ladderLTI`.** -/
theorem ladder_realization :
    ladderParsed.netlist.sparseRealization ladderCert.dec ladderCert.real ladderParsed.probes =
      ladderLTI.toSystem := by
  obtain ⟨hA, hB, hC⟩ := ladder_rows
  simp only [Netlist.sparseRealization, RatLTI.toSystem, realOfSparse_eq_of_eqSparse hA,
    realOfSparse_eq_of_eqSparse hB, realOfSparse_eq_of_eqSparse hC, realOfSparse_sparseOfRows]
  rfl

/-- The port impedance of the checked realization of `ladderText` at `i ω`. -/
noncomputable def ladderZin (ω : ℝ) : ℂ :=
  drivingPointImpedance (ladderParsed.netlist.sparseRealization ladderCert.dec ladderCert.real
    ladderParsed.probes) (ω * I)

/-- The three bands, in rad/s. -/
def band₁ : FreqBand := ⟨0, some 100000⟩

/-- The second band. -/
def band₂ : FreqBand := ⟨100000, some 1000000⟩

/-- The third band. -/
def band₃ : FreqBand := ⟨1000000, some 10000000⟩

/-- The direct bounds on the first band. -/
def direct₁ : ImmittanceBounds := ⟨some 329, some 1201, some (-540), some 0, some 538, some 1201⟩

/-- The direct bounds on the second band. -/
def direct₂ : ImmittanceBounds := ⟨some 121, some 330, some (-426), some (-61), some 135, some 539⟩

/-- The direct bounds on the third band. -/
def direct₃ : ImmittanceBounds := ⟨some 100, some 122, some (-62), some (-9), some 101, some 136⟩

theorem ladder_direct_checks :
    poleFreeOn ladderLTI band₁ = true ∧ poleFreeOn ladderLTI band₂ = true ∧
      poleFreeOn ladderLTI band₃ = true ∧
      (portAdmittance ladderLTI)⁻¹.checkOn band₁ direct₁ = true ∧
      (portAdmittance ladderLTI)⁻¹.checkOn band₂ direct₂ = true ∧
      (portAdmittance ladderLTI)⁻¹.checkOn band₃ direct₃ = true := by
  decide +kernel

/-- **Direct bounds** on the input impedance of the ladder read from `ladderText`, on the three
bands. -/
theorem ladder_direct {ω : ℝ} (h0 : 0 ≤ ω) :
    (band₁.Mem ω → direct₁.Holds (ladderZin ω)) ∧ (band₂.Mem ω → direct₂.Holds (ladderZin ω)) ∧
      (band₃.Mem ω → direct₃.Holds (ladderZin ω)) := by
  obtain ⟨g1, g2, g3, h1, h2, h3⟩ := ladder_direct_checks
  rw [ladderZin, ladder_realization]
  exact ⟨fun hω => drivingPointImpedance_holds g1 h1 h0 hω,
    fun hω => drivingPointImpedance_holds g2 h2 h0 hω,
    fun hω => drivingPointImpedance_holds g3 h3 h0 hω⟩

/-! ### The ladder composed from its elements -/

/-- A resistance `R` (an impedance), or a conductance. -/
def res (R : ℚ) : Immittance := ⟨[R], [1]⟩

/-- The admittance `C s` of a capacitor (or the impedance `L s` of an inductor). -/
def cap (C : ℚ) : Immittance := ⟨[0, C], [1]⟩

/-- The input impedance of the ladder from its elements:
`R1 + 1 / (s C1 + 1 / (R2 + 1 / (s C2 + 1 / RL)))`. -/
def ladderZ : Immittance :=
  (((((res 1000)⁻¹ + cap (1 / 100000000))⁻¹ + res 100)⁻¹ + cap (1 / 100000000))⁻¹ + res 100)

/-- The exact bounds of a resistance. -/
def resBounds (R : ℚ) : ImmittanceBounds := ⟨some R, some R, some 0, some 0, some R, some R⟩

/-- The bounds of the admittance `C s` at `s = i ω`, `ω ∈ [lo, hi]`. -/
def capBounds (C lo hi : ℚ) : ImmittanceBounds :=
  ⟨some 0, some 0, some (C * lo), some (C * hi), some (C * lo), some (C * hi)⟩

/-- **The composed bounds** of the ladder's input impedance on `[lo, hi]`, from the element bounds
along the ladder, in the order of `ladderZ`. -/
def ladderBounds (lo hi : ℚ) : ImmittanceBounds :=
  ((((((resBounds 1000).inv.add (capBounds (1 / 100000000) lo hi)).inv.add (resBounds 100)).inv.add
    (capBounds (1 / 100000000) lo hi)).inv.add (resBounds 100)))

/-- **Composition along the ladder.** If the element checks accept and each reciprocal is taken
of bounds away from zero, `ladderZ` encloses its value at `i ω` in `ladderBounds lo hi`. -/
theorem ladderZ_encloses {B : FreqBand} {lo hi : ℚ}
    (hR : (res 100).checkOn B (resBounds 100) = true)
    (hL : (res 1000).checkOn B (resBounds 1000) = true)
    (hC : (cap (1 / 100000000)).checkOn B (capBounds (1 / 100000000) lo hi) = true)
    (h₁ : (resBounds 1000).awayFromZero = true)
    (h₂ : ((resBounds 1000).inv.add (capBounds (1 / 100000000) lo hi)).awayFromZero = true)
    (h₃ : (((resBounds 1000).inv.add (capBounds (1 / 100000000) lo hi)).inv.add
      (resBounds 100)).awayFromZero = true)
    (h₄ : ((((resBounds 1000).inv.add (capBounds (1 / 100000000) lo hi)).inv.add
      (resBounds 100)).inv.add (capBounds (1 / 100000000) lo hi)).awayFromZero = true)
    {ω : ℝ} (h0 : 0 ≤ ω) (hω : B.Mem ω) :
    ladderZ.Encloses (ladderBounds lo hi) (ω * I) := by
  have eR := Immittance.encloses_of_checkOn hR h0 hω
  have eL := Immittance.encloses_of_checkOn hL h0 hω
  have eC := Immittance.encloses_of_checkOn hC h0 hω
  exact ((((eL.inv h₁).add eC).inv h₂ |>.add eR).inv h₃ |>.add eC).inv h₄ |>.add eR

/-- The element checks, the reciprocal conditions, the identity of `ladderZ` with the
realization's impedance, and the denominator check, on the three bands. -/
theorem ladder_composed_checks :
    ladderZ.sameAs (portAdmittance ladderLTI)⁻¹ = true ∧
      (∀ B ∈ [band₁, band₂, band₃], (res 100).checkOn B (resBounds 100) = true ∧
        (res 1000).checkOn B (resBounds 1000) = true ∧
        (portAdmittance ladderLTI)⁻¹.checkOn B {} = true ∧
        (cap (1 / 100000000)).checkOn B (capBounds (1 / 100000000) B.lo (B.hi.getD 0)) = true ∧
        (resBounds 1000).awayFromZero = true ∧
        ((resBounds 1000).inv.add (capBounds (1 / 100000000) B.lo (B.hi.getD 0))).awayFromZero =
          true ∧
        (((resBounds 1000).inv.add (capBounds (1 / 100000000) B.lo (B.hi.getD 0))).inv.add
          (resBounds 100)).awayFromZero = true ∧
        ((((resBounds 1000).inv.add (capBounds (1 / 100000000) B.lo (B.hi.getD 0))).inv.add
          (resBounds 100)).inv.add (capBounds (1 / 100000000) B.lo (B.hi.getD 0))).awayFromZero =
          true) := by
  decide +kernel

/-- **Composed bounds** on the input impedance of the ladder read from `ladderText`: on each band
`[lo, hi]`, the bounds `ladderBounds lo hi` composed from the elements hold for the driving-point
impedance of the checked realization. -/
theorem ladder_composed {B : FreqBand} (hB : B ∈ [band₁, band₂, band₃]) {ω : ℝ} (h0 : 0 ≤ ω)
    (hω : B.Mem ω) : (ladderBounds B.lo (B.hi.getD 0)).Holds (ladderZin ω) := by
  obtain ⟨hs, hb⟩ := ladder_composed_checks
  obtain ⟨hR, hL, hden, hC, h₁, h₂, h₃, h₄⟩ := hb B hB
  have hG : poleFreeOn ladderLTI B = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl <;> decide +kernel
  rw [ladderZin, ladder_realization]
  exact drivingPointImpedance_holds_of_sameAs hG hden hs h0 hω
    (ladderZ_encloses hR hL hC h₁ h₂ h₃ h₄ h0 hω)

/-- **A violated bound**: `|Z| ≤ 1100 Ω` fails on `[0, 10⁵] rad/s`, at a rational `ω` found by
the verdict. -/
theorem ladder_not_le : ∃ ω : ℝ, 0 ≤ ω ∧ band₁.Mem ω ∧ 1100 < ‖ladderZin ω‖ := by
  have hG : poleFreeOn ladderLTI band₁ = true := by decide +kernel
  have h := (portAdmittance ladderLTI)⁻¹.verdict_holds band₁ { absHi := some 1100 }
  generalize hv : (portAdmittance ladderLTI)⁻¹.verdict band₁ { absHi := some 1100 } = v at h
  cases v with
  | proved => exact absurd hv (by decide +kernel)
  | inconclusive => exact absurd hv (by decide +kernel)
  | violated w =>
    obtain ⟨hB, -, hno⟩ := h
    have hw0 : (0 : ℝ) ≤ w := by
      by_contra hn
      exact hno fun h => absurd h hn
    refine ⟨w, hw0, hB, ?_⟩
    obtain ⟨hc, hs⟩ := charCoeffs_ne_zero_of_poleFreeOn hG hB
    rw [ladderZin, ladder_realization]
    change 1100 < ‖drivingPointImpedance (ι := Fin 2) ladderLTI.toSystem _‖
    rw [drivingPointImpedance_eq hc hs]
    by_contra hn
    refine hno fun _ => ⟨by simp, by simp, by simp, by simp, by simp, fun a ha => ?_⟩
    simp only [Option.mem_def, Option.some.injEq] at ha
    subst ha
    simpa using not_lt.1 hn

end CslibFrontierTests.PortImmittance
