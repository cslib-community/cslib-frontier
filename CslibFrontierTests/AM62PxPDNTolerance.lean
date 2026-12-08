/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

-- `import all` reads the witness netlists and certificates of `AM62PxPDNBox` and the bank of
-- `AM62PxPDNComposed`.
import all CslibFrontierTests.AM62PxPDNBox
import all CslibFrontierTests.AM62PxPDNComposed
import CslibFrontier.Languages.Electrical.NetlistTolerance

/-! # The AM62Px PDN over a declared tolerance box

Part of the pilot #9376 (milestone 3): the `VDD_CORE` network of `CslibFrontierTests.AM62PxPDN`
with its component tolerances **declared** next to the netlist, as a
`Cslib.Electrical.Text.ToleranceDecl`, instead of only in a doc comment.

## The declared box and its witnesses (milestone 3, item 4)

`lumpDecl` declares the tolerance box of `AM62PxPDNBox` (#9450) on the lumped netlist read from
`lumpText`, with fifteen parameters, each with its range and the element it sets:

* `R_eff` and `R_VRM` in `[1, 3] mΩ` and the VRM plus spreading inductance in `[1.3, 3.3] nH`
  (assumptions around the values of `CslibFrontierTests.AM62PxPDN`; the `3 mΩ` maximum of
  `R_eff` is Table 7-9's, note 7);
* per group of `m` parts of nominal capacitance `c` (`groupDecl`): the ESR in `[10, 100] mΩ` and
  the intrinsic ESL plus the loop inductance in `[0.5, 2.5] nH` (SPRAC76H p. 12 and Table 7-9,
  notes 2 and 8; applied to every group, an assumption), and the capacitance factor
  `κ = (1 + t) (1 - d)` in `[0.56, 1.1]` for the tolerance `t ∈ [-20 %, +10 %]` and the DC-bias
  derating `d ∈ [0, 30 %]` (assumptions). `capFactor_range` checks that one factor in
  `[0.56, 1.1]` declares exactly the capacitances the two ranges do. The lumped elements are
  `ESR / m`, `L / m` and `m c κ`, so the coefficients are `1 / m`, `1 / m` and `m c`.

`lumpDecl_declared` checks that the declaration is attached to `lumpText`: each name is one
resistor, inductor or capacitor of the netlist read from it, none is declared twice, and
`lumpText` itself is the instance at the admitted values `nominal`.

The four witness points of `AM62PxPDNBox` are then given as parameter values, not as netlists:
`witnesses_substitute` checks that each is admitted and that substituting it into the netlist
read from `lumpText` gives exactly the netlist read from the witness text. So the witnesses'
violations are violations of the declared design: `lumpDecl_fails_target` states that, in each
of the three Table 7-9 bands, some admitted instance of `lumpText` has a certified stable
realization whose port impedance exceeds the band's target at a frequency of the band, and
`lumpDecl_fails_esr10` that moving one parameter (the `10 µF` ESR to `100 mΩ`) suffices for the
first band. The violations themselves are the point checks of `AM62PxPDNBox`.

## The nested boxes `U_ρ` (positive side)

The declared box is far too wide for the target. Shrinking every declared range towards the
nominal value of `pdnText` by a factor `ρ` gives nested boxes `U_ρ`, with `U_1` the declared box
and `U_0` the nominal design (#7465, milestone 7). `tolBank ρ` is `U_ρ` **part by part**: the
VRM path as one series R–L with `R_eff + R_VRM` and the inductance in their shrunk ranges, and
each of the 24 capacitors with its own ESR, ESL plus loop inductance and capacitance in the
shrunk ranges (fixed but unknown, chosen independently). The loop inductance is not separated
from the ESL: their sum is the declared parameter, with nominal value `ESL + 1.5 nH`.

`tolerance_impedance_le`: **over `U_(1/10)` the network meets the target**, with
`|Z| ≤ 12 / 15 / 27 mΩ` on the three bands at every `f > 0`, composed from the branch
enclosures as in `AM62PxPDNComposed`. The ESR and capacitance ranges need the form of
`Cslib.Electrical.ImmittanceBounds.projInvOk` for a range of resistances. The certificates
`tolBand1`–`tolBand3` have 20, 6 and 1 pieces. `nominal_mem_tolBank` checks that the nominal
values lie in every `U_ρ`.

Both statements are about the **independent-part bank** `tolBank`: `tolerance_impedance_le`
bounds `|Z|` for every choice of the 2 + 3 · 24 independent part values in `tolBank (1 / 10)`.
The certified `ρ = 1 / 10` is a lower bound on the tolerable shrink factor of that bank, not its
maximum: an untrusted search with the same composed checks fails in the first band from
`ρ = 1 / 8` on, near `2.9 · 10⁶ rad/s` (about `0.47 MHz`, the first anti-resonance); this
failure of the search is not a theorem. The witnesses above show failures of the **declared
lumped netlist** `lumpText` over the declared box (`lumpDecl_fails_target`), not of
`tolBank 1`: the bank of `tolBank` is the composed model of `AM62PxPDNComposed` and is not tied
to the netlist of an instance, which needs the realization of a netlist with symbolic values
(#10758, open).

## Kernel cost (`decide +kernel`, one thread)

Measured with one thread on the whole file: about `4.5 s` wall time and `1.8 GB`, including
the `1.1 s` of loading the imports. The declaration and substitution checks
(`lumpDecl_declared`, `witnesses_substitute`) compare small rational netlists; the violations
reuse the point checks of `AM62PxPDNBox`, which are not repeated here; the three band checks
over `U_(1/10)` are `27` pieces of rational arithmetic.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.AM62PxPDNTolerance

open Set Complex Real Cslib.LinearAlgebra Cslib.Electrical Cslib.Electrical.Text
open CslibFrontierTests.AM62PxPDN CslibFrontierTests.AM62PxPDNBox
open CslibFrontierTests.AM62PxPDNComposed

/-! ### The declaration -/

/-- The capacitance factor `(1 + t) (1 - d)` of a part with tolerance `t ∈ [-20 %, +10 %]` and
DC-bias derating `d ∈ [0, 30 %]` lies in `[0.56, 1.1]`, and every value there is attained. So
one parameter in `[0.56, 1.1]` per group declares the same capacitances as the two. -/
theorem capFactor_range (κ : ℚ) :
    (∃ t d : ℚ, -1 / 5 ≤ t ∧ t ≤ 1 / 10 ∧ 0 ≤ d ∧ d ≤ 3 / 10 ∧ κ = (1 + t) * (1 - d)) ↔
      14 / 25 ≤ κ ∧ κ ≤ 11 / 10 := by
  constructor
  · rintro ⟨t, d, ht₁, ht₂, hd₁, hd₂, rfl⟩
    constructor <;> nlinarith
  · rintro ⟨h₁, h₂⟩
    rcases le_total κ (4 / 5) with h | h
    · exact ⟨-1 / 5, 1 - 5 / 4 * κ, le_rfl, by norm_num, by linarith, by linarith, by ring⟩
    · exact ⟨κ - 1, 0, by linarith, by linarith, le_rfl, by norm_num, by ring⟩

/-- A group of `m` parts of nominal capacitance `c`, lumped into the elements `R`, `L`, `C` of
one branch: the ESR in `[10, 100] mΩ` (`R = ESR / m`), the intrinsic ESL plus the loop inductance
in `[0.5, 2.5] nH` (`L = (ESL + loop) / m`), and the capacitance factor in `[0.56, 1.1]`
(`C = m c κ`, `capFactor_range`). -/
def groupDecl (R L C : String) (m c : ℚ) : ToleranceDecl :=
  [⟨[(R.toList, 1 / m)], 1 / 100, 1 / 10⟩,
    ⟨[(L.toList, 1 / m)], 1 / 2000000000, 1 / 400000000⟩,
    ⟨[(C.toList, m * c)], 14 / 25, 11 / 10⟩]

/-- **The tolerance box of `AM62PxPDNBox`, declared on `lumpText`**: `R_eff` and `R_VRM` in
`[1, 3] mΩ`, the VRM plus spreading inductance in `[1.3, 3.3] nH`, and per group the ESR, the
inductance and the capacitance factor of `groupDecl`. Fifteen parameters. -/
def lumpDecl : ToleranceDecl :=
  [⟨[("REFF".toList, 1)], 1 / 1000, 3 / 1000⟩, ⟨[("RVRM".toList, 1)], 1 / 1000, 3 / 1000⟩,
    ⟨[("LVRM".toList, 1)], 13 / 10000000000, 33 / 10000000000⟩] ++
  groupDecl "R100N" "L100N" "C100N" 5 (1 / 10000000) ++
  groupDecl "R1U" "L1U" "C1U" 16 (1 / 1000000) ++
  groupDecl "R2U2" "L2U2" "C2U2" 1 (11 / 5000000) ++
  groupDecl "R10U" "L10U" "C10U" 2 (1 / 100000)

/-- The parameters of one group: ESR, ESL plus loop inductance, capacitance factor. -/
def grp (esr l κ : ℚ) : List ℚ := [esr, l, κ]

/-- The nominal values of `lumpText`: `3 mΩ`, `2 mΩ`, `2.3 nH`, and per group the ESR, the
ESL plus `1.5 nH` of loop inductance, and the factor `0.9` (`10 %` derating). -/
def nominal : List ℚ :=
  [3 / 1000, 1 / 500, 23 / 10000000000] ++ grp (1 / 25) (1 / 500000000) (9 / 10) ++
    grp (1 / 50) (21 / 10000000000) (9 / 10) ++ grp (3 / 200) (23 / 10000000000) (9 / 10) ++
    grp (1 / 100) (1 / 400000000) (9 / 10)

/-- **The declaration is attached to `lumpText`**: every declared name is one resistor,
inductor or capacitor of the netlist read from `lumpText`, no name is declared twice, and
`lumpText` is the instance at the admitted values `nominal`. -/
theorem lumpDecl_declared : lumpDecl.Declared lumpParsed nominal := by
  decide +kernel

/-! ### The witnesses of `AM62PxPDNBox` as instances -/

/-- The point `w1`: `R_eff = R_VRM = 1 mΩ`, `3.3 nH`, every part at `10 mΩ`, `0.5 nH` and the
factor `0.56`. -/
def w1Params : List ℚ :=
  [1 / 1000, 1 / 1000, 33 / 10000000000] ++ grp (1 / 100) (1 / 2000000000) (14 / 25) ++
    grp (1 / 100) (1 / 2000000000) (14 / 25) ++ grp (1 / 100) (1 / 2000000000) (14 / 25) ++
    grp (1 / 100) (1 / 2000000000) (14 / 25)

/-- The point `w2`: as `w1` for the `0.1 µF` group but with the factor `0.5656`, and the other
groups at `10 mΩ`, `2.5 nH` and the factor `1.1`. -/
def w2Params : List ℚ :=
  [1 / 1000, 1 / 1000, 33 / 10000000000] ++ grp (1 / 100) (1 / 2000000000) (707 / 1250) ++
    grp (1 / 100) (1 / 400000000) (11 / 10) ++ grp (1 / 100) (1 / 400000000) (11 / 10) ++
    grp (1 / 100) (1 / 400000000) (11 / 10)

/-- The point `w3`: as `w2` with the factor `0.56` for the `0.1 µF` group. -/
def w3Params : List ℚ :=
  [1 / 1000, 1 / 1000, 33 / 10000000000] ++ grp (1 / 100) (1 / 2000000000) (14 / 25) ++
    grp (1 / 100) (1 / 400000000) (11 / 10) ++ grp (1 / 100) (1 / 400000000) (11 / 10) ++
    grp (1 / 100) (1 / 400000000) (11 / 10)

/-- The point `esr10`: `nominal` with the `10 µF` ESR at `100 mΩ`. -/
def esr10Params : List ℚ :=
  [3 / 1000, 1 / 500, 23 / 10000000000] ++ grp (1 / 25) (1 / 500000000) (9 / 10) ++
    grp (1 / 50) (21 / 10000000000) (9 / 10) ++ grp (3 / 200) (23 / 10000000000) (9 / 10) ++
    grp (1 / 10) (1 / 400000000) (9 / 10)

/-- **The witnesses are admitted instances of the declared design**: each parameter list is in
the declared box, and substituting it into the netlist read from `lumpText` gives exactly the
netlist read from the witness text of `AM62PxPDNBox`. -/
theorem witnesses_substitute :
    (lumpDecl.Admits w1Params ∧ lumpDecl.substitute w1Params lumpParsed = w1Parsed) ∧
      (lumpDecl.Admits w2Params ∧ lumpDecl.substitute w2Params lumpParsed = w2Parsed) ∧
      (lumpDecl.Admits w3Params ∧ lumpDecl.substitute w3Params lumpParsed = w3Parsed) ∧
      (lumpDecl.Admits esr10Params ∧ lumpDecl.substitute esr10Params lumpParsed = esr10Parsed) := by
  decide +kernel

/-- The port impedance at `f` hertz of the instance at `θ`, for the realization checked by the
certificate `c`. -/
noncomputable def instImpedance (θ : List ℚ) (c : NetlistCert) (f : ℝ) : ℂ :=
  impedance ((lumpDecl.substitute θ lumpParsed).netlist.sparseRealization c.dec c.real
    (lumpDecl.substitute θ lumpParsed).probes) f

/-- **The declared design fails the banded target over its declared tolerances**, in each of
the three bands of SPRAC76H Table 7-9: for each band there are admitted parameter values and a
certificate accepted for the instance (exponential stability and the checked realization), and
a frequency in the band at which the port impedance of the instance exceeds the band's target.
(The instances are `w1`, `w2` and `w3`.) -/
theorem lumpDecl_fails_target :
    (∃ θ c, lumpDecl.Admits θ ∧ c.Guarantee (lumpDecl.substitute θ lumpParsed) ∧
      ∃ f : ℝ, 0 ≤ f ∧ f ≤ 10 ^ 6 ∧ 12 / 1000 < ‖instImpedance θ c f‖) ∧
    (∃ θ c, lumpDecl.Admits θ ∧ c.Guarantee (lumpDecl.substitute θ lumpParsed) ∧
      ∃ f : ℝ, 10 ^ 6 ≤ f ∧ f ≤ 2 * 10 ^ 7 ∧ 20 / 1000 < ‖instImpedance θ c f‖) ∧
    (∃ θ c, lumpDecl.Admits θ ∧ c.Guarantee (lumpDecl.substitute θ lumpParsed) ∧
      ∃ f : ℝ, 2 * 10 ^ 7 ≤ f ∧ f ≤ 5 * 10 ^ 7 ∧ 40 / 1000 < ‖instImpedance θ c f‖) := by
  obtain ⟨⟨h1, e1⟩, ⟨h2, e2⟩, ⟨h3, e3⟩, -⟩ := witnesses_substitute
  refine ⟨⟨w1Params, w1Cert, h1, ?_, ?_⟩, ⟨w2Params, w2Cert, h2, ?_, ?_⟩,
    ⟨w3Params, w3Cert, h3, ?_, ?_⟩⟩
  · rw [e1]; exact guarantee_of_checkText_of_parse w1Text_parse w1Text_check
  · simp only [instImpedance]; exact w1_impedance_gt
  · rw [e2]; exact guarantee_of_checkText_of_parse w2Text_parse w2Text_check
  · simp only [instImpedance]; exact w2_impedance_gt
  · rw [e3]; exact guarantee_of_checkText_of_parse w3Text_parse w3Text_check
  · simp only [instImpedance]; exact w3_impedance_gt

/-- **One parameter moved from the nominal design is enough**: the instance with the `10 µF`
ESR at `100 mΩ` (inside the declared range) and every other parameter nominal fails the
`12 mΩ` band. -/
theorem lumpDecl_fails_esr10 :
    ∃ c, lumpDecl.Admits esr10Params ∧
      c.Guarantee (lumpDecl.substitute esr10Params lumpParsed) ∧
      ∃ f : ℝ, 0 ≤ f ∧ f ≤ 10 ^ 6 ∧ 12 / 1000 < ‖instImpedance esr10Params c f‖ := by
  obtain ⟨-, -, -, h, e⟩ := witnesses_substitute
  refine ⟨esr10Cert, h, ?_, ?_⟩
  · rw [e]; exact guarantee_of_checkText_of_parse esr10Text_parse esr10Text_check
  · simp only [instImpedance]; exact esr10_impedance_gt

/-- **A missing name has no value**, also in a netlist whose names do not match its branches:
`valueOf?` looks the name up with `List.idxOf?` and does not fall back to a branch at the index
`idxOf` returns on a miss (the length of the name list). -/
example : (⟨⟨1, 0, [⟨1, 0, .resistor 42⟩]⟩, [], [], []⟩ : ParsedNetlist).valueOf?
    "missing".toList = none := by
  decide +kernel

/-! ### The nested boxes `U_ρ` and the certified `ρ = 1 / 10` -/

/-- The range `[nom - ρ (nom - lo), nom + ρ (hi - nom)]`: the declared range `[lo, hi]` shrunk
towards the nominal value `nom` by the factor `ρ` (`ρ = 1` is `[lo, hi]`, `ρ = 0` is `nom`). -/
def shrink (nom lo hi ρ : ℚ) : ℚ × ℚ := (nom - ρ * (nom - lo), nom + ρ * (hi - nom))

/-- The box of one capacitor part in `U_ρ`: the ranges of `groupDecl` per part, shrunk towards
the nominal ESR `esr`, the nominal ESL plus loop inductance `l`, and the nominal factor `0.9`;
the capacitance is the factor times `c`. -/
def tolPart (esr l c ρ : ℚ) : RLCBox :=
  ⟨⟨(shrink esr (1 / 100) (1 / 10) ρ).1, (shrink esr (1 / 100) (1 / 10) ρ).2,
    (shrink l (1 / 2000000000) (1 / 400000000) ρ).1,
    (shrink l (1 / 2000000000) (1 / 400000000) ρ).2⟩,
    (shrink (9 / 10) (14 / 25) (11 / 10) ρ).1 * c, (shrink (9 / 10) (14 / 25) (11 / 10) ρ).2 * c⟩

/-- **The nested tolerance boxes `U_ρ`**, part by part: the VRM and static path as one series
R–L with `R_eff + R_VRM` in `[2, 6] mΩ` and the inductance in `[1.3, 3.3] nH`, and each of the
24 capacitors with its own ESR, inductance and capacitance in the box `tolPart`, all shrunk
towards the nominal values of `pdnText` by the factor `ρ`. At `ρ = 1` these are the ranges of
`lumpDecl`, part by part instead of per group. -/
def tolBank (ρ : ℚ) : SeriesBank :=
  ⟨⟨(shrink (1 / 200) (1 / 500) (3 / 500) ρ).1, (shrink (1 / 200) (1 / 500) (3 / 500) ρ).2,
    (shrink (23 / 10000000000) (13 / 10000000000) (33 / 10000000000) ρ).1,
    (shrink (23 / 10000000000) (13 / 10000000000) (33 / 10000000000) ρ).2⟩,
    [(5, tolPart (1 / 25) (1 / 500000000) (1 / 10000000) ρ),
      (16, tolPart (1 / 50) (21 / 10000000000) (1 / 1000000) ρ),
      (1, tolPart (3 / 200) (23 / 10000000000) (11 / 5000000) ρ),
      (2, tolPart (1 / 100) (1 / 400000000) (1 / 100000) ρ)]⟩

/-- The certificate for `|Z| ≤ 12 mΩ` on `band₁` over `tolBank (1 / 10)`. -/
def tolBand1 : List SeriesBank.Piece :=
  [⟨0, 392700, 9939 / 10000, 1101 / 10000, 126376518 / 657169,
      [(-1812 / 461087), (-30831 / 826096), (-31779 / 405109), (-51149 / 190725)]⟩,
    ⟨392700, 1570800, 47985201 / 50000000, 3509649 / 12500000, 146647417 / 990848,
      [(-18799 / 471734), (-366447 / 993082), (-345494 / 456099), (-769785 / 382708)]⟩,
    ⟨1570800, 2221447, 2989701 / 3125000, 7269273 / 25000000, 75477213 / 639026,
      [(-29615 / 510634), (-84720 / 162341), (-431323 / 414795), (-682820 / 316039)]⟩,
    ⟨2221447, 2641760, 4927 / 5000, 1701 / 10000, 15968551 / 174200,
      [(-14590 / 371877), (-285451 / 936490), (-431949 / 863095), 818866 / 999901]⟩,
    ⟨2641760, 2758721, 24907509 / 25000000, 8529147 / 100000000, 73047874 / 917765,
      [(-4671 / 242081), (-62341 / 650632), (-51219 / 949639), 2098549 / 471220]⟩,
    ⟨2758721, 2880860, 4999 / 5000, 89 / 5000, 32383148 / 469377,
      [(-1445 / 674896), 35445 / 521027, 24130 / 73627, 5020499 / 729628]⟩,
    ⟨2880860, 2943943, 99880011 / 100000000, (-4789521 / 100000000), 53607535 / 886216,
      [4957 / 347372, 229506 / 947975, 545948 / 743703, 4805591 / 505572]⟩,
    ⟨2943943, 3008407, 9961 / 10000, (-11 / 125), 30689018 / 562927,
      [15355 / 617501, 331408 / 937537, 866479 / 873146, 6865983 / 617767]⟩,
    ⟨3008407, 3041166, 2481 / 2500, (-307 / 2500), 40227151 / 804572,
      [16721 / 484167, 188119 / 412830, 1095427 / 890107, 7764100 / 613793]⟩,
    ⟨3041166, 3074282, 1237 / 1250, (-359 / 2500), 20474268 / 436261,
      [9001 / 222694, 387968 / 749857, 1291643 / 940285, 12773179 / 943449]⟩,
    ⟨3074282, 3107759, 9863 / 10000, (-1647 / 10000), 6821185 / 155598,
      [31435 / 675949, 580103 / 998160, 1512409 / 994071, 14394555 / 995747]⟩,
    ⟨3107759, 3141600, 49125087 / 50000000, (-18588141 / 100000000), 26736110 / 656209,
      [33133 / 628231, 623098 / 963831, 1143081 / 683369, 13934989 / 905159]⟩,
    ⟨3141600, 3175810, 97820217 / 100000000, (-20727927 / 100000000), 25943546 / 689357,
      [51208 / 865531, 651347 / 912618, 1586658 / 867775, 16044061 / 980671]⟩,
    ⟨3175810, 3210392, 19468053 / 20000000, (-22867713 / 100000000), 25547159 / 739757,
      [51809 / 788330, 618937 / 791171, 1947149 / 979801, 12229774 / 705069]⟩,
    ⟨3210392, 3280690, 48305169 / 50000000, (-25787421 / 100000000), 15917295 / 533168,
      [65071 / 872535, 115114 / 131713, 1845228 / 839675, 6413359 / 345321]⟩,
    ⟨3280690, 3352528, 9537 / 10000, (-3007 / 10000), 10268952 / 432221,
      [11433 / 129293, 65713 / 64509, 1551074 / 612435, 20041574 / 970699]⟩,
    ⟨3352528, 3425939, 23487651 / 25000000, (-34226577 / 100000000), 9505520 / 532383,
      [94495 / 922103, 665793 / 571276, 201841 / 70256, 4690092 / 206029]⟩,
    ⟨3425939, 3736013, 4503 / 5000, (-2173 / 5000), 295270 / 90061,
      [4424 / 33487, 552257 / 376396, 2309139 / 649394, 23093728 / 875555]⟩,
    ⟨3736013, 4442893, 90280971 / 100000000, (-42985701 / 100000000), (-493739 / 196994),
      [140242 / 981545, 1148823 / 715301, 2853610 / 724237, 29585083 / 950163]⟩,
    ⟨4442893, 6283200, 81101889 / 100000000, (-1169883 / 2000000), (-15647716 / 778513),
      [200731 / 871999, 2486431 / 972327, 3932809 / 627870, 35637691 / 882087]⟩]

/-- The certificate for `|Z| ≤ 15 mΩ` on `band₂` over `tolBank (1 / 10)`. -/
def tolBand2 : List SeriesBank.Piece :=
  [⟨6283000, 9136872, 4911 / 5000, (-469 / 2500), 677135 / 677666,
      [83552 / 735661, 1408059 / 825308, 4713397 / 883885, 33459553 / 968651]⟩,
    ⟨9136872, 13287033, 20067993 / 25000000, (-59624037 / 100000000), (-13525979 / 701876),
      [201958 / 406487, 3519025 / 534961, 12756877 / 616649, (-6333943 / 667138)]⟩,
    ⟨13287033, 28098877, 2279 / 2500, (-411 / 1000), (-7713629 / 874756),
      [393930 / 739139, 6466937 / 624357, (-740303 / 288824), (-3000948 / 679195)]⟩,
    ⟨28098877, 59422363, 1209879 / 2500000, 87501249 / 100000000, 3299755 / 528756,
      [(-4363069 / 625740), 737240 / 86203, 5369471 / 757984, 5489549 / 891199]⟩,
    ⟨59422363, 86413262, 289 / 500, 102 / 125, 3407871 / 852887,
      [(-3236955 / 567658), 938279 / 186052, 2781382 / 634095, 2772641 / 708005]⟩,
    ⟨86413262, 125664000, 13988601 / 100000000, 49505049 / 50000000, 1730130 / 525983,
      [4193107 / 748611, 1385407 / 362886, 2979683 / 861614, 2415084 / 761543]⟩]

/-- The certificate for `|Z| ≤ 27 mΩ` on `band₃` over `tolBank (1 / 10)`. -/
def tolBand3 : List SeriesBank.Piece :=
  [⟨125660000, 314160000, 909909 / 20000000, 9989001 / 10000000, 1273983 / 961385,
      [412634 / 252315, 1410043 / 943990, 999631 / 727500, 542009 / 425797]⟩]


theorem tol_band1 : (tolBank (1 / 10)).bandCheck (12 / 1000) 0 6283200 tolBand1 = true := by
  decide +kernel

theorem tol_band2 :
    (tolBank (1 / 10)).bandCheck (15 / 1000) 6283000 125664000 tolBand2 = true := by
  decide +kernel

theorem tol_band3 :
    (tolBank (1 / 10)).bandCheck (27 / 1000) 125660000 314160000 tolBand3 = true := by
  decide +kernel

/-- **The banded target holds over `U_(1/10)`**: for every element value of the VRM path and of
each of the 24 capacitors in its own box of `tolBank (1 / 10)` (fixed but unknown, chosen
independently), the port impedance `1 / Y` of the bank at every `f > 0` of the three Table 7-9
bands is at most `12`, `15` and `27 mΩ`, so within the targets `12 / 20 / 40 mΩ`. -/
theorem tolerance_impedance_le {Rv Lv : ℝ} {R L C : ℕ → ℕ → ℝ}
    (hm : (tolBank (1 / 10)).Mem Rv Lv R L C) {f : ℝ} (hf : 0 < f) :
    (f ≤ 10 ^ 6 → ‖((tolBank (1 / 10)).admittance Rv Lv R L C (2 * π * f))⁻¹‖ ≤ 12 / 1000) ∧
      (10 ^ 6 ≤ f → f ≤ 2 * 10 ^ 7 →
        ‖((tolBank (1 / 10)).admittance Rv Lv R L C (2 * π * f))⁻¹‖ ≤ 15 / 1000) ∧
      (2 * 10 ^ 7 ≤ f → f ≤ 5 * 10 ^ 7 →
        ‖((tolBank (1 / 10)).admittance Rv Lv R L C (2 * π * f))⁻¹‖ ≤ 27 / 1000) := by
  refine ⟨fun h₁ => ?_, fun h₁ h₂ => ?_, fun h₁ h₂ => ?_⟩
  · have := SeriesBank.norm_inv_admittance_le_hz tol_band1 hm hf (mem_band₁ hf.le h₁)
    push_cast at this; exact this
  · have := SeriesBank.norm_inv_admittance_le_hz tol_band2 hm hf (mem_band₂ h₁ h₂)
    push_cast at this; exact this
  · have := SeriesBank.norm_inv_admittance_le_hz tol_band3 hm hf (mem_band₃ h₁ h₂)
    push_cast at this; exact this

/-- `U_ρ` is not empty: the nominal values of `pdnText` (with the loop inductance `1.5 nH`) are
in `tolBank ρ` for every `ρ ≥ 0`. -/
theorem nominal_mem_tolBank {ρ : ℚ} (hρ : 0 ≤ ρ) :
    (tolBank ρ).Mem (1 / 200) (23 / 10000000000) capR
      (capL fun _ _ => 3 / 2000000000) capC := by
  have hρ' : (0 : ℝ) ≤ ρ := by exact_mod_cast hρ
  refine ⟨?_, fun g hg j _ => ?_⟩
  · simp only [RLBox.Mem, tolBank, shrink, mem_Icc]
    push_cast
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  · have hg4 : g < 4 := by simpa [tolBank] using hg
    interval_cases g <;>
      simp only [SeriesBank.group, tolBank, tolPart, shrink, RLCBox.Mem, RLBox.Mem, capR, capL,
        capC, AM62PxPDNComposed.amBank, AM62PxPDNBranches.p100n, AM62PxPDNBranches.p1u,
        AM62PxPDNBranches.p2u2, AM62PxPDNBranches.p10u, AM62PxPDNBranches.partBox,
        List.getD_cons_zero, List.getD_cons_succ, mem_Icc] <;>
      push_cast <;> refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

end CslibFrontierTests.AM62PxPDNTolerance
