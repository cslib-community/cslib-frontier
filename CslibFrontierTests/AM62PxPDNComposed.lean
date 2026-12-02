/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

-- `import all` reads the private band definitions and the netlist realization of
-- `AM62PxPDN`, the branch boxes of `AM62PxPDNBranches` and the per-group model of `AM62PxPDNLoop`;
-- none of these test modules has a public section.
import all CslibFrontierTests.AM62PxPDN
import all CslibFrontierTests.AM62PxPDNBranches
import all CslibFrontierTests.AM62PxPDNLoop
import CslibFrontier.Languages.Electrical.SeriesBankBounds

/-! # The AM62Px banded target, composed from the branches

The third part of the pilot #9376 (milestone 3): the banded target `|Z| ≤ 12 / 20 / 40 mΩ` of
SPRAC76H Table 7-9 (p. 37) for the AM62Px `VDD_CORE` network, certified **compositionally** from
the branch enclosures of `CslibFrontierTests.AM62PxPDNBranches`, with no Sturm check and no
realization of the whole network. The branch models and their assumptions are those of
`CslibFrontierTests.AM62PxPDN`.

## The network and the parameters

`amBank` is the VRM and static path (`5 mΩ`, `2.3 nH`) in parallel with `5 × 0.1 µF`,
`16 × 1 µF`, `1 × 2.2 µF` and `2 × 10 µF` parts, each part with the box of
`AM62PxPDNBranches` (its ESR, its derated capacitance, and its intrinsic ESL plus a loop
inductance in `[0, 1.5 nH]`). The loop inductance `ℓ g j` of part `j` of group `g` is a fixed but
unknown real number, **chosen independently for each of the 24 capacitors** (`bankImpedance`).

## The route (`Cslib.Electrical.SeriesBank.norm_inv_admittance_le`)

On a piece `[ω₁, ω₂]` of a band, each branch's impedance enclosure (`RLCBox.impedance_holds`)
fixes its resistance and puts its reactance in an interval, for every loop inductance; its
admittance then lies on an arc. The admittances are summed in a direction `c` with `|c| ≤ 1`
(`|Y| ≥ Re (c Y) = Σ Re (c Y_b)`), with one rational lower bound per branch type, checked as a
quadratic in the reactance. The impedance bound is the reciprocal (`ImmittanceBounds.inv`).

Summing the rectangular admittance enclosures of `AM62PxPDNBranches` instead does not reach the
target, however fine the pieces (untrusted floating-point scan, `10⁴` pieces per band): the
interval product of `ImmittanceBounds.inv` gives about `11.9 / 80 / 117 mΩ`, and the exact
rectangle around each branch's arc about `11.5 / 44.6 / 44.1 mΩ`. The second and third bands
fail near `19.7 MHz` and at `20 MHz`, where the `0.1 µF` parts can be capacitive or inductive
(their self-resonance lies in `11.86–23.73 MHz` over the loop range) and a rectangle pairs the
largest susceptance of an arc with its smallest conductance. These are failures of the rectangle
route, not of the network.

The pieces were found by an untrusted bisection (exact rationals for every emitted check). They
are refined where the bound is tight: in `band₁` about `20` pieces of width about `0.5 %` lie
around `3.26 · 10⁶ rad/s`, the first anti-resonance of `lossless_antiresonance` (`0.519 MHz`);
in `band₂` about `10` lie in `0.95–1.07 · 10⁸ rad/s` (`15–17 MHz`), inside the self-resonance
interval of the `0.1 µF` part.

## What is certified

* `composed_impedance_le`: `|Z| ≤ 11.6 mΩ` up to `1 MHz`, `16.8 mΩ` on `1–20 MHz` and
  `26.3 mΩ` on `20–50 MHz`, at every `f > 0`, for every assignment of the 24 loop inductances
  (`boxBand1`–`boxBand3`: `31`, `17` and `2` pieces). `composed_target` is the Table 7-9 target.
* `composed_loopImpedance_le`: the same bounds for the per-group model of `AM62PxPDNLoop`
  (#9822), whose four group inductances are the special case of equal inductances within a group
  (`loopImpedance_eq`).
* `composed_pdn_impedance_le`: at the nominal loop inductance `1.5 nH` (the boxes `topBox`),
  `|Z| ≤ 10.7 / 9.5 / 26.3 mΩ` for the port impedance of the checked realization of `pdnText`
  (`nomBand1`–`nomBand3`: `31`, `9` and `1` pieces), through `loopImpedance_nominal`.

The statements are for `f > 0`: the R–L–C impedance `R + L s + 1 / (C s)` has the junk value
`R + L s` at `s = 0`. At `f = 0` the capacitors are open and `|Z| = 5 mΩ` (`pdn_impedance_le`).

## Composed vs. monolithic (milestone 4)

Certified `max |Z|` by band: (a) monolithic at the nominal loop inductance
(`pdn_impedance_le`, #9437); (b) composed at the nominal loop inductance; (c) composed, 24
independent loop inductances in `[0, 1.5 nH]`; (d) monolithic over the per-group box (#9822,
which certifies the targets themselves).

| band | (a) | (b) | (b) / (a) | (c) | (d) |
|---|---|---|---|---|---|
| `0–1 MHz` | `10.7 mΩ` | `10.7 mΩ` | `1.00` | `11.6 mΩ` | `12 mΩ` |
| `1–20 MHz` | `9.5 mΩ` | `9.5 mΩ` | `1.00` | `16.8 mΩ` | `20 mΩ` |
| `20–50 MHz` | `26.3 mΩ` | `26.3 mΩ` | `1.00` | `26.3 mΩ` | `40 mΩ` |

An untrusted scan puts the exact nominal maxima at `10.64`, `9.49` and `26.25 mΩ`, and the
maxima over the per-group box at about `11.5`, `16.5` and `26.2 mΩ`
(`AM62PxPDNLoop`); the composed bounds are within `1 %` and `2 %` of them.

## Kernel cost (`decide +kernel`, one thread)

Measured with one thread, as wall time less the `1.1 s` of loading the imports: about `5.5 s`
and `1.8 GB` for this file, nearly all of it the six band checks (`91` pieces, each `5`
quadratic checks). The checks are rational arithmetic only; their cost is linear in the number
of pieces times the number of branch types.

Against the number of distinct branches (untrusted benchmark files, not part of the library:
the three bands for the target `12 / 20 / 40 mΩ`, `21` pieces, each part split into equal
parallel copies with capacitances perturbed by up to `0.5 %` so that no two are equal):

| distinct capacitor branches | kernel time, three bands | peak memory |
|---|---|---|
| `4` (`amBank`, grouped) | `0.8 s` | `1.6 GB` |
| `24` | `4.2 s` | `2.0 GB` |
| `48` | `8.7 s` | `2.5 GB` |
| `96` | `18.6 s` | `3.7 GB` |

The monolithic band check of `AM62PxPDN` takes `79 s` for one band at `11` distinct capacitor
branches and runs out of memory at `14 GB` at `13`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.AM62PxPDNComposed

open Set Complex Real Cslib.LinearAlgebra Cslib.Electrical CslibFrontierTests.AM62PxPDN
open CslibFrontierTests.AM62PxPDNBranches CslibFrontierTests.AM62PxPDNLoop

/-! ### The bank -/

/-- The AM62Px `VDD_CORE` network as a parallel bank: the VRM and static path `vrmBox`, and the
groups `5 × 0.1 µF`, `16 × 1 µF`, `1 × 2.2 µF` and `2 × 10 µF` (in the order of `capGroups`),
each part with its loop inductance anywhere in `[0, 1.5 nH]` (the boxes of `AM62PxPDNBranches`). -/
def amBank : SeriesBank := ⟨vrmBox, [(5, p100n), (16, p1u), (1, p2u2), (2, p10u)]⟩

/-- A box with its inductance fixed at the top of its range: the part at the nominal loop
inductance `1.5 nH` of `pdnGroups`. -/
def topBox (P : RLCBox) : RLCBox := ⟨⟨P.R₁, P.R₂, P.L₂, P.L₂⟩, P.C₁, P.C₂⟩

/-- The bank at the nominal loop inductance `1.5 nH`. -/
def nomBank : SeriesBank := ⟨vrmBox, amBank.groups.map fun g => (g.1, topBox g.2)⟩

/-- The ESR of the parts of group `g`. -/
noncomputable def capR (g : ℕ) (_ : ℕ) : ℝ := (amBank.group g).2.R₁

/-- The capacitance of the parts of group `g`. -/
noncomputable def capC (g : ℕ) (_ : ℕ) : ℝ := (amBank.group g).2.C₁

/-- The inductance of part `j` of group `g`: its intrinsic ESL plus its loop inductance
`ℓ g j`. -/
noncomputable def capL (ℓ : ℕ → ℕ → ℝ) (g j : ℕ) : ℝ := (amBank.group g).2.L₁ + ℓ g j

/-- The **port impedance** at `f` hertz of the network with loop inductance `ℓ g j` on part `j`
of group `g`: `1 / Y (2π f i)` for the admittance of the bank. -/
noncomputable def bankImpedance (ℓ : ℕ → ℕ → ℝ) (f : ℝ) : ℂ :=
  (amBank.admittance (1 / 200) (23 / 10000000000) capR (capL ℓ) capC (2 * π * f))⁻¹

/-- **Every part's loop inductance in `[0, 1.5 nH]`** puts the element values in the boxes. -/
theorem amBank_mem {ℓ : ℕ → ℕ → ℝ}
    (hℓ : ∀ g < 4, ∀ j < (amBank.group g).1, ℓ g j ∈ Icc (0 : ℝ) (3 / 2000000000)) :
    amBank.Mem (1 / 200) (23 / 10000000000) capR (capL ℓ) capC := by
  refine ⟨by simp only [RLBox.Mem, amBank, vrmBox]; norm_num, fun g hg j hj => ?_⟩
  have hg4 : g < 4 := by simpa [amBank] using hg
  have h := hℓ g hg4 j hj
  simp only [capR, capL, capC]
  interval_cases g <;> exact mem_partBox h

/-- At the nominal loop inductance the element values are in the boxes of `nomBank`. -/
theorem nomBank_mem :
    nomBank.Mem (1 / 200) (23 / 10000000000) capR (capL fun _ _ => 3 / 2000000000) capC := by
  refine ⟨by simp only [RLBox.Mem, nomBank, vrmBox]; norm_num, fun g hg j _ => ?_⟩
  simp only [nomBank, amBank, List.length_map, List.length_cons, List.length_nil] at hg
  simp only [capR, capL, capC]
  interval_cases g <;>
    simp [RLCBox.Mem, RLBox.Mem, SeriesBank.group, nomBank, amBank, topBox, p100n, p1u, p2u2,
      p10u, partBox, loopMax]

/-- `nomBank` and `amBank` have the same admittance for the same element values. -/
theorem nomBank_admittance (Rv Lv : ℝ) (R L C : ℕ → ℕ → ℝ) (ω : ℝ) :
    nomBank.admittance Rv Lv R L C ω = amBank.admittance Rv Lv R L C ω := by
  rfl

/-! ### The certificates -/

/-- The certificate for `|Z| ≤ 11.6 mΩ` on `band₁`, for every part's loop inductance. -/
def boxBand1 : List SeriesBank.Piece :=
  [⟨0, 392700, 497 / 500, 1091 / 10000, 190977883 / 972715,
      [(-828 / 217531), (-30550 / 846637), (-14025 / 184898), (-199708 / 763479)]⟩,
    ⟨392700, 1570800, 95920407 / 100000000, 1129887 / 4000000, 3327355 / 21768,
      [(-37318 / 952413), (-195234 / 539003), (-377989 / 507705), (-667439 / 327760)]⟩,
    ⟨1570800, 2221447, 47725227 / 50000000, 1489851 / 5000000, 102081801 / 828746,
      [(-30484 / 524739), (-387740 / 741747), (-859555 / 821676), (-105175 / 46304)]⟩,
    ⟨2221447, 2641760, 2473 / 2500, 1463 / 10000, 36184657 / 383980,
      [(-28967 / 889036), (-5529 / 23320), (-221045 / 616287), 1194382 / 982241]⟩,
    ⟨2641760, 2880860, 999 / 1000, 441 / 10000, 69724939 / 908665,
      [(-8590 / 981047), 8209 / 961957, 91757 / 496540, 2512334 / 503509]⟩,
    ⟨2880860, 2943943, 389961 / 390625, (-2829717 / 50000000), 34863947 / 535994,
      [7092 / 408439, 264639 / 938224, 475693 / 579240, 644253 / 73730]⟩,
    ⟨2943943, 3008407, 2489751 / 2500000, (-8969103 / 100000000), 51078647 / 853993,
      [24356 / 916705, 111553 / 294468, 570856 / 546963, 8235673 / 825402]⟩,
    ⟨3008407, 3074282, 99220077 / 100000000, (-6209379 / 50000000), 31750805 / 583217,
      [27396 / 749633, 370597 / 766689, 668407 / 520769, 8734171 / 772949]⟩,
    ⟨3074282, 3107759, 247 / 250, (-771 / 5000), 49881635 / 988998,
      [29237 / 639683, 462123 / 796940, 1270955 / 843989, 1541190 / 122797]⟩,
    ⟨3107759, 3141600, 98500149 / 100000000, (-8609139 / 50000000), 43861300 / 920041,
      [24016 / 468525, 585101 / 917322, 1504846 / 918415, 1253588 / 94455]⟩,
    ⟨3141600, 3158659, 98220177 / 100000000, (-9369063 / 50000000), 35357113 / 774725,
      [43068 / 767141, 279157 / 405074, 732957 / 417253, 7921887 / 568657]⟩,
    ⟨3158659, 3175810, 1961 / 2000, (-491 / 2500), 21171073 / 478336,
      [11616 / 196807, 331451 / 460862, 475261 / 260367, 7190568 / 502723]⟩,
    ⟨3175810, 3193054, 4893 / 5000, (-257 / 1250), 13458737 / 314023,
      [57733 / 931410, 339341 / 452430, 1435049 / 756956, 13259666 / 903073]⟩,
    ⟨3193054, 3210392, 97660233 / 100000000, (-5369463 / 25000000), 39779442 / 959429,
      [50073 / 770701, 668151 / 855373, 244524 / 124325, 4898371 / 325154]⟩,
    ⟨3210392, 3227824, 48725127 / 50000000, (-69993 / 312500), 39395617 / 983333,
      [49733 / 731441, 587368 / 722857, 2029606 / 995583, 8516342 / 551211]⟩,
    ⟨3227824, 3245351, 2431 / 2500, (-583 / 2500), 811307 / 20980,
      [44812 / 630681, 127057 / 150471, 2103901 / 996498, 11160921 / 704593]⟩,
    ⟨3245351, 3262973, 9701 / 10000, (-97 / 400), 7762344 / 208295,
      [69999 / 943805, 676157 / 771214, 585343 / 267879, 13507984 / 832051]⟩,
    ⟨3262973, 3280690, 48385161 / 50000000, (-12588741 / 50000000), 25598086 / 713711,
      [68966 / 892137, 848242 / 932821, 1633321 / 722888, 12459907 / 749191]⟩,
    ⟨3280690, 3298504, 9653 / 10000, (-2611 / 10000), 32038141 / 929467,
      [64201 / 797642, 545877 / 579245, 2029101 / 869047, 7863509 / 461661]⟩,
    ⟨3298504, 3316414, 9627 / 10000, (-169 / 625), 29971612 / 906273,
      [64288 / 768105, 912567 / 935311, 1121228 / 465095, 1572721 / 90198]⟩,
    ⟨3316414, 3334422, 96000399 / 100000000, (-27967203 / 100000000), 6807542 / 214895,
      [84266 / 969365, 430700 / 426771, 2374000 / 954501, 17403142 / 975419]⟩,
    ⟨3334422, 3352528, 9573 / 10000, (-289 / 1000), 19919392 / 657653,
      [85979 / 953091, 595819 / 571127, 1244921 / 485403, 2132694 / 116843]⟩,
    ⟨3352528, 3389035, 9533 / 10000, (-151 / 500), 27556799 / 979588,
      [89716 / 948081, 1088322 / 999863, 1265487 / 474545, 14686999 / 782671]⟩,
    ⟨3389035, 3425939, 592 / 625, (-1603 / 5000), 19142207 / 754408,
      [44609 / 440143, 77165 / 66633, 2354683 / 833464, 11051431 / 563874]⟩,
    ⟨3425939, 3463245, 9407 / 10000, (-3391 / 10000), 22370397 / 988124,
      [106840 / 987649, 1171812 / 953737, 2868113 / 960575, 10323109 / 505006]⟩,
    ⟨3463245, 3500957, 9339 / 10000, (-143 / 400), 12861776 / 645215,
      [63999 / 556004, 1233917 / 948964, 2450909 / 778368, 10739032 / 504335]⟩,
    ⟨3500957, 3577618, 23087691 / 25000000, (-7669233 / 20000000), 14357237 / 910289,
      [100526 / 807167, 947653 / 678598, 1758649 / 522605, 453151 / 20267]⟩,
    ⟨3577618, 3736013, 22507749 / 25000000, (-43505649 / 100000000), 7200453 / 932501,
      [58164 / 404263, 1545197 / 969897, 3328359 / 874324, 8519104 / 347593]⟩,
    ⟨3736013, 4074151, 8459 / 10000, (-5333 / 10000), (-254635 / 37411),
      [158617 / 865685, 1127289 / 565955, 3854307 / 820112, 17149132 / 596213]⟩,
    ⟨4074151, 4442893, 1923 / 2500, (-639 / 1000), (-11377199 / 548659),
      [35502 / 148811, 1228909 / 479891, 4992332 / 832993, 23841687 / 675736]⟩,
    ⟨4442893, 6283200, 17128287 / 25000000, (-18208179 / 25000000), (-24339968 / 773185),
      [281761 / 952533, 1864415 / 592453, 4463113 / 609267, 37755003 / 904450]⟩]

/-- The certificate for `|Z| ≤ 16.8 mΩ` on `band₂`, for every part's loop inductance. -/
def boxBand2 : List SeriesBank.Piece :=
  [⟨6283000, 9136872, 19988001 / 20000000, (-129987 / 4000000), 4070083 / 440230,
      [30689 / 982969, 676064 / 801243, 2876635 / 973794, 22960277 / 509557]⟩,
    ⟨9136872, 13287033, 42305769 / 50000000, (-53284671 / 100000000), (-14651064 / 981257),
      [280604 / 606873, 4818425 / 849046, 13887605 / 917038, (-279976 / 42017)]⟩,
    ⟨13287033, 28098877, 3429657 / 4000000, (-25727427 / 50000000), (-10871669 / 911475),
      [248677 / 371981, 2659100 / 290367, (-4284179 / 923225), (-2228962 / 312737)]⟩,
    ⟨28098877, 59422363, 2149 / 2500, 5109 / 10000, 3700952 / 933887,
      [(-1367081 / 779155), 5376032 / 877631, 1231441 / 261649, 3619941 / 936719]⟩,
    ⟨59422363, 86413262, 27527247 / 50000000, 20867913 / 25000000, 805061 / 188680,
      [(-3127696 / 556801), 4593949 / 872739, 2214647 / 489788, 3601996 / 901021]⟩,
    ⟨86413262, 94893840, 289 / 500, 102 / 125, 3533309 / 930453,
      [(-1770523 / 335668), 1515502 / 327577, 336605 / 84077, 2491846 / 701131]⟩,
    ⟨94893840, 97140968, 6629 / 10000, 7487 / 10000, 3179259 / 930775,
      [(-795257 / 200171), 60272 / 14349, 2568142 / 708933, 944808 / 294745]⟩,
    ⟨97140968, 98284408, 442 / 625, 707 / 1000, 2965455 / 928096,
      [(-2434231 / 791523), 770213 / 194794, 1622187 / 476834, 1358158 / 452137]⟩,
    ⟨98284408, 99441308, 7333 / 10000, 6799 / 10000, 2334767 / 767679,
      [(-1995879 / 803519), 3737281 / 989588, 3181967 / 980413, 60125 / 21006]⟩,
    ⟨99441308, 100611826, 9489051 / 12500000, 65083491 / 100000000, 2551765 / 885401,
      [(-848631 / 462317), 1902387 / 529462, 614655 / 199336, 582743 / 214588]⟩,
    ⟨100611826, 101796122, 7843 / 10000, 6203 / 10000, 1639043 / 602663,
      [(-774101 / 681258), 239186 / 70227, 2772626 / 950105, 949889 / 370173]⟩,
    ⟨101796122, 102994358, 1617 / 2000, 1471 / 2500, 2133363 / 835046,
      [(-379590 / 979139), 2195568 / 682765, 2527369 / 918963, 1948153 / 806992]⟩,
    ⟨102994358, 104206699, 1663 / 2000, 1111 / 2000, 1039417 / 435075,
      [266627 / 657193, 2738732 / 905573, 326403 / 126454, 2195687 / 971015]⟩,
    ⟨104206699, 106674359, 43025697 / 50000000, 50924907 / 100000000, 1739852 / 810675,
      [221383 / 152111, 688196 / 251411, 469912 / 201651, 1227541 / 602891]⟩,
    ⟨106674359, 109200455, 5609439 / 6250000, 44085591 / 100000000, 1174236 / 643175,
      [1808446 / 560531, 2096466 / 886169, 1996966 / 997343, 355531 / 204344]⟩,
    ⟨109200455, 114433521, 1147 / 1250, 159 / 400, 1478831 / 938382,
      [3891439 / 828388, 556039 / 270786, 321844 / 185423, 1129824 / 750607]⟩,
    ⟨114433521, 125664000, 1709 / 2000, 2597 / 5000, 1751294 / 947847,
      [1540954 / 365077, 2062185 / 902446, 1642363 / 831691, 500527 / 287122]⟩]

/-- The certificate for `|Z| ≤ 26.3 mΩ` on `band₃`, for every part's loop inductance. -/
def boxBand3 : List SeriesBank.Piece :=
  [⟨125660000, 198689068, 6333 / 10000, 7739 / 10000, 560462 / 328053,
      [2300589 / 938971, 1642906 / 842467, 1283627 / 734736, 1576480 / 994719]⟩,
    ⟨198689068, 314160000, 181 / 5000, 9993 / 10000, 1279164 / 924743,
      [743683 / 442205, 1389235 / 912094, 1228820 / 886267, 1048269 / 823270]⟩]

/-- The certificate for `|Z| ≤ 10.7 mΩ` on `band₁`, at the nominal loop inductance. -/
def nomBand1 : List SeriesBank.Piece :=
  [⟨0, 392700, 497 / 500, 1091 / 10000, 190977883 / 972715,
      [(-828 / 217531), (-30550 / 846637), (-14025 / 184898), (-199708 / 763479)]⟩,
    ⟨392700, 1570800, 95920407 / 100000000, 1129887 / 4000000, 3327355 / 21768,
      [(-37318 / 952413), (-195234 / 539003), (-377989 / 507705), (-667439 / 327760)]⟩,
    ⟨1570800, 2221447, 47725227 / 50000000, 1489851 / 5000000, 102081801 / 828746,
      [(-30484 / 524739), (-387740 / 741747), (-859555 / 821676), (-105175 / 46304)]⟩,
    ⟨2221447, 2422505, 1977 / 2000, 1511 / 10000, 87455347 / 847348,
      [(-7951 / 255720), (-229639 / 970683), (-225083 / 588539), 1342711 / 880733]⟩,
    ⟨2422505, 2641760, 99580041 / 100000000, 1809819 / 20000000, 84285354 / 943927,
      [(-15225 / 789557), (-16652 / 162335), (-70712 / 854793), 796064 / 211033]⟩,
    ⟨2641760, 2758721, 9999 / 10000, (-9999 / 20000000), 53990005 / 705193,
      [2337 / 979699, 56937 / 486550, 398707 / 911185, 6854791 / 928686]⟩,
    ⟨2758721, 2819129, 389961 / 390625, (-5689431 / 100000000), 9097681 / 131945,
      [2908 / 175053, 267730 / 994031, 107557 / 135183, 8447909 / 863263]⟩,
    ⟨2819129, 2849827, 99620037 / 100000000, (-8609139 / 100000000), 37760436 / 581045,
      [3973 / 162531, 335510 / 950377, 677353 / 682598, 6631387 / 596912]⟩,
    ⟨2849827, 2880860, 99460053 / 100000000, (-10288971 / 100000000), 9063050 / 145523,
      [11084 / 381549, 217309 / 540719, 286345 / 258779, 8729733 / 736246]⟩,
    ⟨2880860, 2896503, 993 / 1000, (-589 / 5000), 47563300 / 789437,
      [4123 / 123951, 379415 / 849082, 854312 / 704757, 11765849 / 935969]⟩,
    ⟨2896503, 2912231, 309969 / 312500, (-789921 / 6250000), 46697383 / 793230,
      [28321 / 793357, 423136 / 895247, 615990 / 484087, 10370941 / 799905]⟩,
    ⟨2912231, 2928044, 2477 / 2500, (-169 / 1250), 4391011 / 76400,
      [32555 / 851848, 145421 / 291240, 11531 / 8639, 10119356 / 756777]⟩,
    ⟨2928044, 2943943, 12368763 / 12500000, (-14388561 / 100000000), 29034817 / 517723,
      [32178 / 790061, 741 / 1409, 348947 / 249806, 13708908 / 994987]⟩,
    ⟨2943943, 2959928, 98820117 / 100000000, (-15268473 / 100000000), 16291768 / 297923,
      [40024 / 924417, 5069 / 9165, 746755 / 511351, 6741444 / 474977]⟩,
    ⟨2959928, 2976000, 98680131 / 100000000, (-1009899 / 6250000), 43108975 / 809153,
      [44848 / 976705, 421123 / 725067, 1519688 / 996453, 1697116 / 116113]⟩,
    ⟨2976000, 2992160, 49265073 / 50000000, (-3409659 / 20000000), 43579843 / 840206,
      [46375 / 954889, 434026 / 712909, 1241222 / 780397, 14420935 / 958604]⟩,
    ⟨2992160, 3008407, 49185081 / 50000000, (-3589641 / 20000000), 48678821 / 964904,
      [25477 / 496935, 224949 / 352933, 1531492 / 924153, 9680121 / 625367]⟩,
    ⟨3008407, 3024742, 98200179 / 100000000, (-3769623 / 20000000), 42711638 / 871125,
      [22169 / 410549, 402506 / 604165, 634480 / 367911, 6353069 / 399078]⟩,
    ⟨3024742, 3041166, 9803 / 10000, (-79 / 400), 11104130 / 233201,
      [43390 / 764417, 159549 / 229426, 1729843 / 964897, 15187737 / 927997]⟩,
    ⟨3041166, 3057679, 1223 / 1250, (-1033 / 5000), 46182891 / 999898,
      [6295 / 105663, 699521 / 964672, 663653 / 356392, 9747403 / 579535]⟩,
    ⟨3057679, 3074282, 19528047 / 20000000, (-21567843 / 100000000), 42976471 / 960119,
      [61121 / 979300, 433124 / 573607, 1147774 / 594061, 12638747 / 731540]⟩,
    ⟨3074282, 3090975, 609 / 625, (-281 / 1250), 40182171 / 927172,
      [32883 / 503639, 330353 / 420578, 906733 / 452675, 16098080 / 907349]⟩,
    ⟨3090975, 3107759, 4861 / 5000, (-117 / 500), 40888009 / 975798,
      [58464 / 856999, 235141 / 288033, 956363 / 460857, 11318047 / 621415]⟩,
    ⟨3107759, 3141600, 96920307 / 100000000, (-24607539 / 100000000), 3197471 / 80470,
      [7965 / 110654, 532219 / 622025, 1922488 / 887597, 16354802 / 871179]⟩,
    ⟨3141600, 3175810, 2411 / 2500, (-661 / 2500), 7154678 / 193929,
      [75206 / 964483, 112218 / 122129, 1438202 / 621619, 3168213 / 160484]⟩,
    ⟨3175810, 3210392, 11988801 / 12500000, (-7069293 / 25000000), 33484223 / 983443,
      [79651 / 947052, 832961 / 846979, 1797969 / 729533, 18923651 / 912800]⟩,
    ⟨3210392, 3280690, 1903 / 2000, (-769 / 2500), 11309343 / 380320,
      [85274 / 924695, 999604 / 935997, 2382465 / 895714, 11394902 / 519567]⟩,
    ⟨3280690, 3425939, 93380661 / 100000000, (-4469553 / 12500000), 17276993 / 812637,
      [24973 / 229039, 1233356 / 992395, 1063606 / 347161, 10416463 / 426869]⟩,
    ⟨3425939, 3736013, 89001099 / 100000000, (-22787721 / 50000000), 1173449 / 217258,
      [116674 / 809117, 1326086 / 824821, 1587263 / 406302, 1489001 / 50416]⟩,
    ⟨3736013, 4442893, 39306069 / 50000000, (-3089691 / 5000000), (-18010992 / 977813),
      [209552 / 989227, 1607039 / 695521, 274577 / 49568, 19441629 / 490310]⟩,
    ⟨4442893, 6283200, 8909109 / 12500000, (-35066493 / 50000000), (-914053 / 31827),
      [54679 / 191218, 2363049 / 753214, 6604792 / 867041, 52894626 / 919097]⟩]

/-- The certificate for `|Z| ≤ 9.5 mΩ` on `band₂`, at the nominal loop inductance. -/
def nomBand2 : List SeriesBank.Piece :=
  [⟨6283000, 9136872, 1213 / 1250, 2413 / 10000, 4156181 / 195444,
      [(-153181 / 879321), (-284735 / 385416), (-221066 / 746721), 34647069 / 603977]⟩,
    ⟨9136872, 11018254, 89801019 / 100000000, (-43985601 / 100000000), (-4854708 / 476243),
      [306954 / 783407, 5743657 / 992657, 2395556 / 117413, 2626791 / 818383]⟩,
    ⟨11018254, 13287033, 6853 / 10000, (-3641 / 5000), (-3149985 / 139858),
      [418096 / 546415, 275485 / 25232, 15700273 / 401826, (-9277104 / 589667)]⟩,
    ⟨13287033, 28098877, 1797 / 2000, (-4389 / 10000), (-6633245 / 713063),
      [591572 / 993491, 6970885 / 575952, (-2344728 / 804575), (-464636 / 91583)]⟩,
    ⟨28098877, 59422363, 4577 / 10000, 8891 / 10000, 5968759 / 901756,
      [(-2921705 / 431467), 1173894 / 132217, 6715957 / 925661, 4538065 / 726679]⟩,
    ⟨59422363, 65254060, 48285171 / 100000000, 87561243 / 100000000, 5755648 / 969825,
      [(-4583856 / 709205), 7551371 / 974162, 5693535 / 884456, 5534455 / 990443]⟩,
    ⟨65254060, 71658079, 14528547 / 20000000, 8589141 / 12500000, 1640576 / 381627,
      [467298 / 858205, 3789997 / 657790, 2555186 / 537907, 3208037 / 785040]⟩,
    ⟨71658079, 86413262, 42425757 / 50000000, 52904709 / 100000000, 1387209 / 501247,
      [9739357 / 610394, 3415001 / 927280, 2732056 / 891081, 1545833 / 585134]⟩,
    ⟨86413262, 125664000, 1181 / 10000, 993 / 1000, 3024037 / 878646,
      [691908 / 116941, 2119973 / 542802, 1964398 / 561861, 2825137 / 888820]⟩]

/-- The certificate for `|Z| ≤ 26.3 mΩ` on `band₃`, at the nominal loop inductance. -/
def nomBand3 : List SeriesBank.Piece :=
  [⟨125660000, 314160000, 181 / 5000, 9993 / 10000, 1279164 / 924743,
      [743683 / 442205, 1389235 / 912094, 1228820 / 886267, 1048269 / 823270]⟩]

/-- The band check of `amBank` for `|Z| ≤ 11.6 mΩ` on `band₁`. -/
theorem box_band1 : amBank.bandCheck (116 / 10000) 0 6283200 boxBand1 = true := by
  decide +kernel

/-- The band check of `amBank` for `|Z| ≤ 16.8 mΩ` on `band₂`. -/
theorem box_band2 : amBank.bandCheck (168 / 10000) 6283000 125664000 boxBand2 = true := by
  decide +kernel

/-- The band check of `amBank` for `|Z| ≤ 26.3 mΩ` on `band₃`. -/
theorem box_band3 : amBank.bandCheck (263 / 10000) 125660000 314160000 boxBand3 = true := by
  decide +kernel

/-- The band check of `nomBank` for `|Z| ≤ 10.7 mΩ` on `band₁`. -/
theorem nom_band1 : nomBank.bandCheck (107 / 10000) 0 6283200 nomBand1 = true := by
  decide +kernel

/-- The band check of `nomBank` for `|Z| ≤ 9.5 mΩ` on `band₂`. -/
theorem nom_band2 : nomBank.bandCheck (95 / 10000) 6283000 125664000 nomBand2 = true := by
  decide +kernel

/-- The band check of `nomBank` for `|Z| ≤ 26.3 mΩ` on `band₃`. -/
theorem nom_band3 : nomBank.bandCheck (263 / 10000) 125660000 314160000 nomBand3 = true := by
  decide +kernel

/-! ### The banded target -/

/-- A band check of a bank with the admittance of `amBank` bounds `bankImpedance` on the band. -/
private theorem norm_bankImpedance_le {M : SeriesBank} {γ lo hi : ℚ} {ps : List SeriesBank.Piece}
    (h : M.bandCheck γ lo hi ps = true) {ℓ : ℕ → ℕ → ℝ}
    (hM : M.admittance (1 / 200) (23 / 10000000000) capR (capL ℓ) capC =
      amBank.admittance (1 / 200) (23 / 10000000000) capR (capL ℓ) capC)
    (hm : M.Mem (1 / 200) (23 / 10000000000) capR (capL ℓ) capC) {f : ℝ} (hf : 0 < f)
    (hB : (⟨lo, some hi⟩ : FreqBand).Mem (2 * π * f)) : ‖bankImpedance ℓ f‖ ≤ γ := by
  have hω : 0 < 2 * π * f := by positivity
  obtain ⟨h₁, h₂⟩ := hB
  rw [abs_of_pos hω] at h₁ h₂
  rw [bankImpedance, ← hM]
  exact SeriesBank.norm_inv_admittance_le h hm hω h₁ (h₂ hi rfl)

/-- **The AM62Px network meets `|Z| ≤ 11.6 / 16.8 / 26.3 mΩ` for every loop inductance of every
part**, composed from the branch enclosures: for each of the 24 capacitors its own loop
inductance `ℓ g j` anywhere in `[0, 1.5 nH]` (fixed but unknown), at every frequency `f > 0` of
the three Table 7-9 bands. -/
theorem composed_impedance_le {ℓ : ℕ → ℕ → ℝ}
    (hℓ : ∀ g < 4, ∀ j < (amBank.group g).1, ℓ g j ∈ Icc (0 : ℝ) (3 / 2000000000))
    {f : ℝ} (hf : 0 < f) :
    (f ≤ 10 ^ 6 → ‖bankImpedance ℓ f‖ ≤ 116 / 10000) ∧
      (10 ^ 6 ≤ f → f ≤ 2 * 10 ^ 7 → ‖bankImpedance ℓ f‖ ≤ 168 / 10000) ∧
      (2 * 10 ^ 7 ≤ f → f ≤ 5 * 10 ^ 7 → ‖bankImpedance ℓ f‖ ≤ 263 / 10000) := by
  have hm := amBank_mem hℓ
  refine ⟨fun h₁ => ?_, fun h₁ h₂ => ?_, fun h₁ h₂ => ?_⟩
  · have := norm_bankImpedance_le box_band1 rfl hm hf (mem_band₁ hf.le h₁)
    push_cast at this; exact this
  · have := norm_bankImpedance_le box_band2 rfl hm hf (mem_band₂ h₁ h₂)
    push_cast at this; exact this
  · have := norm_bankImpedance_le box_band3 rfl hm hf (mem_band₃ h₁ h₂)
    push_cast at this; exact this

/-- **The banded target of Table 7-9, part by part**: `|Z| ≤ 12 mΩ` up to `1 MHz`, `20 mΩ` on
`1–20 MHz` and `40 mΩ` on `20–50 MHz`, for every loop inductance in `[0, 1.5 nH]` chosen
independently for each of the 24 capacitors. -/
theorem composed_target {ℓ : ℕ → ℕ → ℝ}
    (hℓ : ∀ g < 4, ∀ j < (amBank.group g).1, ℓ g j ∈ Icc (0 : ℝ) (3 / 2000000000))
    {f : ℝ} (hf : 0 < f) :
    (f ≤ 10 ^ 6 → ‖bankImpedance ℓ f‖ ≤ 12 / 1000) ∧
      (10 ^ 6 ≤ f → f ≤ 2 * 10 ^ 7 → ‖bankImpedance ℓ f‖ ≤ 20 / 1000) ∧
      (2 * 10 ^ 7 ≤ f → f ≤ 5 * 10 ^ 7 → ‖bankImpedance ℓ f‖ ≤ 40 / 1000) := by
  obtain ⟨h₁, h₂, h₃⟩ := composed_impedance_le hℓ hf
  exact ⟨fun a => (h₁ a).trans (by norm_num), fun a b => (h₂ a b).trans (by norm_num),
    fun a b => (h₃ a b).trans (by norm_num)⟩

/-! ### The link to the per-group model and to the checked netlist -/

/-- The admittance of a series R–L–C branch at `s = i ω`, `ω > 0`, in the polynomial form of
`AM62PxPDNLoop.admittance`. -/
private theorem inv_seriesRLCImpedance {R L C ω : ℝ} (hR : 0 < R) (hC : 0 < C) (hω : 0 < ω) :
    (seriesRLCImpedance R L C (ω * I))⁻¹ =
      C * (ω * I) / (L * C * (ω * I) ^ 2 + R * C * (ω * I) + 1) := by
  have hs : (ω : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hω.ne') I_ne_zero
  have hC' : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  have hω' : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  have hD : (L : ℂ) * C * (ω * I) ^ 2 + R * C * (ω * I) + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, one_im, zero_im, mul_zero,
      zero_mul, add_zero, sub_zero, mul_one, zero_add, pow_two, mul_re] at this
    have : 0 < R * C * ω := by positivity
    linarith
  have hZ : seriesRLCImpedance R L C (ω * I) =
      (L * C * (ω * I) ^ 2 + R * C * (ω * I) + 1) / (C * (ω * I)) := by
    rw [seriesRLCImpedance]
    field_simp
    ring
  rw [hZ, inv_div]

/-- **The per-group model of `AM62PxPDNLoop` is the bank with equal loop inductances in each
group**: at every `f > 0`, `loopImpedance ℓ f` is `bankImpedance` with loop inductance `ℓ g` on
every part of group `g`. -/
theorem loopImpedance_eq {ℓ : ℕ → ℝ} {f : ℝ} (hf : 0 < f) :
    loopImpedance ℓ f = bankImpedance (fun g _ => ℓ g) f := by
  have hω : 0 < 2 * π * f := by positivity
  unfold loopImpedance bankImpedance
  congr 1
  simp only [AM62PxPDNLoop.admittance, SeriesBank.admittance, capGroups, amBank,
    List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, zero_add, add_zero, capR, capL, capC, SeriesBank.group]
  simp only [List.getD_cons_zero, List.getD_cons_succ, p100n, p1u, p2u2, p10u, partBox]
  rw [inv_seriesRLCImpedance (by norm_num) (by norm_num) hω,
    inv_seriesRLCImpedance (by norm_num) (by norm_num) hω,
    inv_seriesRLCImpedance (by norm_num) (by norm_num) hω,
    inv_seriesRLCImpedance (by norm_num) (by norm_num) hω, seriesRLImpedance]
  push_cast
  ring

/-- **The composed route re-proves the per-group range of `AM62PxPDNLoop`** (`loopImpedance_le`,
#9822), with the tighter bounds `11.6 / 16.8 / 26.3 mΩ`, at every `f > 0`. -/
theorem composed_loopImpedance_le {ℓ : ℕ → ℝ}
    (hℓ : ∀ g < 4, ℓ g ∈ Icc (0 : ℝ) (3 / 2000000000))
    {f : ℝ} (hf : 0 < f) :
    (f ≤ 10 ^ 6 → ‖loopImpedance ℓ f‖ ≤ 116 / 10000) ∧
      (10 ^ 6 ≤ f → f ≤ 2 * 10 ^ 7 → ‖loopImpedance ℓ f‖ ≤ 168 / 10000) ∧
      (2 * 10 ^ 7 ≤ f → f ≤ 5 * 10 ^ 7 → ‖loopImpedance ℓ f‖ ≤ 263 / 10000) := by
  rw [loopImpedance_eq hf]
  exact composed_impedance_le (fun g hg _ _ => hℓ g hg) hf

/-- **The checked netlist meets the banded target, composed**: for the port impedance of the
checked realization of `pdnText` (49 states, loop inductance `1.5 nH`), the composed route gives
`|Z| ≤ 10.7 / 9.5 / 26.3 mΩ` at every `f > 0`, the bounds that the monolithic band checks of
`AM62PxPDN` (`pdn_impedance_le`) certify. -/
theorem composed_pdn_impedance_le {f : ℝ} (hf : 0 < f) :
    (f ≤ 10 ^ 6 → ‖impedance (pdnParsed.netlist.sparseRealization pdnCert.dec pdnCert.real
        pdnParsed.probes) f‖ ≤ 107 / 10000) ∧
      (10 ^ 6 ≤ f → f ≤ 2 * 10 ^ 7 → ‖impedance (pdnParsed.netlist.sparseRealization
        pdnCert.dec pdnCert.real pdnParsed.probes) f‖ ≤ 95 / 10000) ∧
      (2 * 10 ^ 7 ≤ f → f ≤ 5 * 10 ^ 7 → ‖impedance (pdnParsed.netlist.sparseRealization
        pdnCert.dec pdnCert.real pdnParsed.probes) f‖ ≤ 263 / 10000) := by
  rw [loopImpedance_nominal (ℓ := fun _ => 3 / 2000000000) (fun _ _ => rfl),
    loopImpedance_eq hf]
  have hM := nomBank_admittance (1 / 200) (23 / 10000000000) capR
    (capL fun _ _ => 3 / 2000000000) capC
  refine ⟨fun h₁ => ?_, fun h₁ h₂ => ?_, fun h₁ h₂ => ?_⟩
  · have := norm_bankImpedance_le nom_band1 (funext hM) nomBank_mem hf (mem_band₁ hf.le h₁)
    push_cast at this; exact this
  · have := norm_bankImpedance_le nom_band2 (funext hM) nomBank_mem hf (mem_band₂ h₁ h₂)
    push_cast at this; exact this
  · have := norm_bankImpedance_le nom_band3 (funext hM) nomBank_mem hf (mem_band₃ h₁ h₂)
    push_cast at this; exact this

end CslibFrontierTests.AM62PxPDNComposed
