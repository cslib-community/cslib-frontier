/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.LinearAlgebra.BoxGainCertificate
import Mathlib.Analysis.Real.Pi.Bounds
import CslibFrontierTests.TIDA060021Tolerance

/-! # TIDA-060021: the stop band relative to DC over the capacitor box

The stop-band reading "attenuation relative to DC" of `CslibFrontierTests.TIDA060021Tolerance`
(the flattened fourth-order board with the `50 Ω` generator, probe at the U1B output `voB`), on the
capacitor face of the BOM box through the fast corner. This is the TIDA-060021 client of #10449,
milestone 3 (`Cslib.LinearAlgebra.BoxGain`).

**The face.** The C0G capacitors `C8`, `C9`, `C12`, `C13` anywhere within `5 %` of their nominal
values (BOM TIDRZ56, `InCapBox`); the resistors at the fast vertex of the BOM box (`R3`, `R6`, `R9`
at `+1 %`, `R1`, `R2`, `R5`, `R8` at `-1 %`). The capacitors carry about `1.5 dB` of the `1.9 dB`
spread of the box. The generator, the load and the OPA2810 macromodel stay at their nominal
values. The other resistor values of the BOM box are not covered: the same checker accepts a
certificate for the whole 11-parameter box (see "Kernel cost" below), but its kernel evaluation is
out of reach.

**The model.** `tidaH q s = N (s / 10 ^ 7, q) / D (s / 10 ^ 7, q)` with capacitances in nF. The
polynomials `tidaN` and `tidaD` (degree 8 and 10 in `s`, multiaffine in the capacitances) were
derived outside Lean by symbolic nodal analysis of the netlist of `TIDA060021Board.boardText`
(the macromodel reduced to its gain `A (s)` and output impedance `Zo (s)`, the probe at `voB`).
There is no checked netlist-to-polynomial link for symbolic component values (#10449, milestone
1). The model is tied to the checked netlist at one vertex: by `fast_transferFunction`, at the
fast corner it is the transfer function of the checked realization of #10365's `fastBoardText`.

## What is certified

* `tida_face_db`: for every capacitor vector `q` in the box and every `f ≥ 4.53 MHz`, the
  attenuation relative to DC is more than `37.447 dB`: `10 ^ (37.447 / 20) ‖H (2π f i)‖ < ‖H 0‖`.
  `tida_face` adds that the denominator vanishes neither at `0` nor at `2π f i`.
* `tida_fast_witness`: at the fast corner (all capacitors at `-5 %`) and
  `f₀ = 28462896 / (2π) Hz ≈ 4.530010 MHz`, the attenuation is at most `37.449 dB`. So the worst
  case over the face and the band is attained at the fast corner, to within `0.002 dB`.
* `fast_transferFunction`: at the fast corner the model is the netlist's transfer function.

## The certificate

`X = N (0) D (s, q)` and `Y = D (0) N (s, q)` (at DC the capacitors drop out), and the claim is
`5556 |Y|² < |X|²` on the face for `ω ≥ ω₀ = 28462800 rad/s`. One cell suffices. It carries three
frequency pieces covering `[ω₀², ∞)` in `u = (ω / 10 ^ 7)²`, each with a sign check per coordinate
and a check of the combination. The pieces and the AM–GM and Cauchy–Schwarz parameters came from
an untrusted exact generator; the kernel checks everything (`tida_check`).

## Kernel cost (`decide +kernel`, one thread)

Measured with `LEAN_NUM_THREADS=1`: `tida_check` about 11 s (the expansion of the 20 terms of
`X` and `Y` on the cell, and 15 Sturm checks of degree at most 10 in `u`), `fastWitness_eq` under
1 s, and `fastLink_eq` about 5 s (the resolvent of the 10-state realization). About 17 s of kernel
time for the file.

**The whole box.** The same generator finds a certificate for all 11 parameters at `37.43 dB`:
6 cells (splits of `C8`, `C9`, `R9`), 4 pieces each, 287 sign checks, with 588 and 576 terms in
`X` and `Y`. The check function returns `true` on it when run as compiled code. In the kernel,
rational arithmetic costs about 1 ms per operation here, and the expansion of one cell alone did
not finish within 14 GB. The estimate for the whole certificate is about an hour, so it is not
part of this file.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.TIDA060021CapacitorBox

open Polynomial Complex Cslib.LinearAlgebra Cslib.LinearAlgebra.BoxGain
open CslibFrontierTests.TIDA060021Tolerance

/-- The denominator `D (σ, p)` (variables `0`–`3`, see `tidaBox`). -/
def tidaD : ParPoly := [
  ⟨[0, 1, 2, 3], [0, 0, 0, 0, (2170872979224901095586318110877994825380892251893/195312500 : ℚ),
    (464807539781322483856830075774661036262893132529601/390625000000 : ℚ),
    (183550007654166960192371290470893837066004471657762837/3125000000000000 : ℚ),
    (1090506511421515308503590266692453405009170011201291213/625000000000000000 : ℚ),
    (508746762843686182506354709659042189390798529409114781/15625000000000000000 : ℚ),
    (143664594947675346331679510010412577863277903408247/390625000000000000 : ℚ),
    (81514837301875715714072596253741081513036129589/39062500000000000 : ℚ)]⟩,
  ⟨[1, 2, 3], [0, 0, 0, (573403435399178205956081111201612549075976699/156250 : ℚ),
    (122659886700315848441523270077562763619485161993/312500000 : ℚ),
    (48147882634870310977969642946112191388710040143091/2500000000000 : ℚ),
    (70965425159409379485998981110156786550702381846751/125000000000000 : ℚ),
    (32853299764652488021547153998049782904575657547697/3125000000000000 : ℚ),
    (9199831644347462726569411265733921379922092239/78125000000000 : ℚ),
    (5193672860392101617716858118095433274099993/7812500000000 : ℚ)]⟩,
  ⟨[0, 2, 3], [0, 0, 0, (349202663866600225519293450958532141227043763/78125 : ℚ),
    (74733063455601974433394325995265792715999812091/156250000 : ℚ),
    (29420965549397336847979921757399956791275700720867/1250000000000 : ℚ),
    (174098168805109478398022276684620419594274772820093/250000000000000 : ℚ),
    (323425596760588943873660263026627424619094880777869/25000000000000000 : ℚ),
    (90851062263784462801127068121839307415837886053/625000000000000 : ℚ),
    (51382683068355136238339636072657079425613261/62500000000000 : ℚ)]⟩,
  ⟨[0, 1, 3], [0, 0, 0, (297929387779419503261314486036178781489/156250 : ℚ),
    (13549892449520741312744249997240461226520505223/312500000 : ℚ),
    (11623493513840273139876210323424920036280676581801/2500000000000 : ℚ),
    (50163945665254105230551052980587443977707751254737/250000000000000 : ℚ),
    (28908055423659346724775173493447697094581634032869/6250000000000000 : ℚ),
    (9339784343684882311379865206846054049078807303/156250000000000 : ℚ),
    (5276539442209377053194609017757853512863261/15625000000000 : ℚ)]⟩,
  ⟨[0, 1, 2], [0, 0, 0, (152843720938984603410064019371505473128/78125 : ℚ),
    (1737840893589014183925634997023818212538480999/39062500 : ℚ),
    (708262546120765188619633061697857171662274743119/156250000000 : ℚ),
    (24478089573721870538737332250393303790836007232549/125000000000000 : ℚ),
    (117105059809117933249153212499061659381950327201729/25000000000000000 : ℚ),
    (38922932092117367063358279575488932016095279873/625000000000000 : ℚ),
    (21939776178518891183421013252245849485621601/62500000000000 : ℚ)]⟩,
  ⟨[2, 3], [0, 0, (36894651880211905161379673907779261632974/25 : ℚ),
    (3944318621081055376894499871277341026946309/25000 : ℚ),
    (1543473824771945153011747189074351149678447583/200000000 : ℚ),
    (1132844471629618215280023082959477683052627549/5000000000 : ℚ),
    (4176571227321686470398678302394111074350241019/1000000000000 : ℚ),
    (1163324557033441516385431940702156060952603/25000000000 : ℚ),
    (654582489568333478944851866345135515611/2500000000 : ℚ)]⟩,
  ⟨[1, 3], [0, 0, (6430079907777364894619740463659910207802/125 : ℚ),
    (1420753684658224156816294923923017820029707/125000 : ℚ),
    (898113692780064785778109657913000904028152309/1000000000 : ℚ),
    (3491264141666422478775175481937438577366214673/100000000000 : ℚ),
    (1905468908508105255575866383440717413856902581/2500000000000 : ℚ),
    (594788264841787831308214814018347002581847/62500000000 : ℚ),
    (334594732152053425780656374980066167789/6250000000 : ℚ)]⟩,
  ⟨[0, 3], [0, 0, (95848754719739295071792730656269998/125 : ℚ),
    (2179610955281177193255737870249760092033493/125000 : ℚ),
    (1868859381416208302908633062344369288263910991/1000000000 : ℚ),
    (2009159028651303215164893171914022354135373683/25000000000 : ℚ),
    (18399953261168457126493631694069648852082296981/10000000000000 : ℚ),
    (5906239917667389678054217693435390576943397/250000000000 : ℚ),
    (3326054039127439703102018744154652246389/25000000000 : ℚ)]⟩,
  ⟨[1, 2], [0, 0, (80630409634642069876601033570154108/125 : ℚ),
    (916771847309207571345488678539112468739489/62500 : ℚ),
    (744011147710651819297199666218760067324751143/500000000 : ℚ),
    (3190924977653542561447465399895144146212643521/50000000000 : ℚ),
    (7559959288601503446513068599640691690614674923/5000000000000 : ℚ),
    (2491458550382341138085391435339152718440451/125000000000 : ℚ),
    (1397088390084230144370136470991757879787/12500000000 : ℚ)]⟩,
  ⟨[0, 2], [0, 0, (2983150759410989161371827622435700424592/125 : ℚ),
    (189012013828458835570005208007970781801884/15625 : ℚ),
    (137203218233966655484127876440479684143799333/125000000 : ℚ),
    (2284878717832657277099788320496870982248455789/50000000000 : ℚ),
    (10730502202700062737540325784042536657014383499/10000000000000 : ℚ),
    (3530313308148806029608262629652681151592363/250000000000 : ℚ),
    (1989888260367468628119014188818905482731/25000000000 : ℚ)]⟩,
  ⟨[0, 1], [0, 0, (41952372746874156980019270288/125 : ℚ),
    (476999548568378817895354525806597327/31250 : ℚ),
    (21694085519392038321710003464407950875179087/125000000 : ℚ),
    (1771304300259749835205095787868855383110240477/100000000000 : ℚ),
    (6497868167084971006491394643861207947503782121/10000000000000 : ℚ),
    (2530348647868929310326761404502735671832577/250000000000 : ℚ),
    (1420184327062832597916296496353203259049/25000000000 : ℚ)]⟩,
  ⟨[3], [0, 20686618278999148892761099778111787600,
    (22848796649902365911956298782339683333/5 : ℚ),
    (14426681610403819763527136406861212730621/40000 : ℚ),
    (111771728328958170947373898489812887562579/8000000 : ℚ),
    (242469383833966266708569413978999924475037/800000000 : ℚ),
    (75196052109516851826137154266462364069/20000000 : ℚ),
    (42158717849901222931768812203559453/2000000 : ℚ)]⟩,
  ⟨[2], [0, 7879543705585606569391589729656820400, (19944102575869365645768157609241737557/5 : ℚ),
    (14410851795894200485054694709686947870059/40000 : ℚ),
    (59561986111823349527155109345335525561683/4000000 : ℚ),
    (138545934176010291828908878901299738522149/400000000 : ℚ),
    (45195027247710424995425422831205002413/10000000 : ℚ),
    (25342497270448085780457369335644581/1000000 : ℚ)]⟩,
  ⟨[1], [0, 9054397302025099690047814746840, (10294947248360361613002763107732693597/50 : ℚ),
    (17740160460311649978417638658983900729239/400000 : ℚ),
    (8159849084967179799190386125308321260563/2500000 : ℚ),
    (429038502143925884932844859740820578539429/4000000000 : ℚ),
    (161011132018919185626944065419825874773/100000000 : ℚ),
    (89953831391409475133978194451792901/10000000 : ℚ)]⟩,
  ⟨[0], [0, 4094059338848818578871948304160, (2327524631699641570230726699985718364/25 : ℚ),
    (4720621018689216800335675172384905558609/100000 : ℚ),
    (169087860192629194734502096150034504924747/40000000 : ℚ),
    (596419687471609940828475968637978346550851/4000000000 : ℚ),
    (229502815938753599825381772870528988587/100000000 : ℚ),
    (128807518225602154076598295742332419/10000000 : ℚ)]⟩,
  ⟨[], [110450369180526871950606234286500000, 68565126397055073519846548747777750,
    (365995663265111664403590149689413957/32 : ℚ), (619530497078466160640942948955116071/800 : ℚ),
    (7874712605447479784441355541040498027/320000 : ℚ),
    (2920735204274863931007129727068699/8000 : ℚ), (1631714648212520638228340858763/800 : ℚ)]⟩]

/-- The numerator `N (σ, p)`. -/
def tidaN : ParPoly := [
  ⟨[2, 3], [0, 0, (936201160698228202755978/125 : ℚ),
    (42579026695682050446839281538223/125000 : ℚ),
    (3873151425975581191847896556852846360301/1000000000 : ℚ),
    (30918709255571893060696543090160027194389/12500000000 : ℚ),
    (271361499610149523446043269462090938273061/625000000000 : ℚ),
    (195872988241577285937187192234333258857/15625000000 : ℚ),
    (155438742217029419128617383749911909/1562500000 : ℚ)]⟩,
  ⟨[3], [0, (-255008114429405410414862080560), (-144974342234141724621685529999786949/25 : ℚ),
    (-405533364339347488929350898898385983263/200000 : ℚ),
    (-213846217165198670254393095128246229207/2500000 : ℚ),
    (-110222837818293751961851115276213755143/125000000 : ℚ),
    (930190424420876778775945597176909/3125000 : ℚ), (738170336258824346562082431033/312500 : ℚ)]⟩,
  ⟨[2], [0, (-277810494008586649573507284240), (-157937694415787717512939210356474471/25 : ℚ),
    (-441806621078910497661756558223799906277/200000 : ℚ),
    (-233057162006110110938862139027672043853/2500000 : ℚ),
    (-120861558997201051875845089023681544797/125000000 : ℚ),
    (448337872817404239396427891501311/3125000 : ℚ), (355787062139705276487094795107/312500 : ℚ)]⟩,
  ⟨[], [9458962082598145594008364993695600000, 574017961337240430623052149231394600,
    (345579585057055814626647384391316551/40 : ℚ), (-1596589358231350954471261554199361/500 : ℚ),
    (-829206230118979953959685025020689/25000 : ℚ), (2129132760692986467383890107/625 : ℚ),
    (3379227746574397254036318/125 : ℚ)]⟩]

/-- The DC numerator `N (0)` (a constant on the face). -/
def tidaN0 : ParPoly := [
  ⟨[], [9458962082598145594008364993695600000]⟩]

/-- The DC denominator `D (0)` (a constant on the face). -/
def tidaD0 : ParPoly := [
  ⟨[], [110450369180526871950606234286500000]⟩]

/-- The box. -/
def tidaBox : BoxSpec where
  m := 4
  at0 := [(19/2000 : ℚ), (19/2000 : ℚ), (513/2000 : ℚ), (513/2000 : ℚ)]
  at1 := [(21/2000 : ℚ), (21/2000 : ℚ), (567/2000 : ℚ), (567/2000 : ℚ)]
  vars := [⟨3, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩]

/-- The Cauchy–Schwarz weights. -/
def tidaW : List Weights := [
  ⟨[6925000000000000000000000000000000000000000000000000000000000000000000000000000,
    803500000000000000000000000000000000000000000000000000000000000000000000000000,
    978500000000000000000000000000000000000000000000000000000000000000000000000000,
    27160000000000000000000000000000000000000000000000000000000000000000000000000,
    27800000000000000000000000000000000000000000000000000000000000000000000000000,
    113500000000000000000000000000000000000000000000000000000000000000000000000000,
    4162000000000000000000000000000000000000000000000000000000000000000000000000,
    3838000000000000000000000000000000000000000000000000000000000000000000000000,
    3220000000000000000000000000000000000000000000000000000000000000000000000000,
    2806000000000000000000000000000000000000000000000000000000000000000000000000,
    109000000000000000000000000000000000000000000000000000000000000000000000000,
    588100000000000000000000000000000000000000000000000000000000000000000000000,
    325400000000000000000000000000000000000000000000000000000000000000000000000,
    16710000000000000000000000000000000000000000000000000000000000000000000000,
    11000000000000000000000000000000000000000000000000000000000000000000000000,
    1688000000000000000000000000000000000000000000000000000000000000000000000],
   [49010000000000000000000000000000000000000000000000000000000000000000,
    6881000000000000000000000000000000000000000000000000000000000000000000,
    7497000000000000000000000000000000000000000000000000000000000000000000,
    1053000000000000000000000000000000000000000000000000000000000000000000000]⟩,
  ⟨[8550000000000000000000000000000000000000000000000000000000000000000000000000000,
    941200000000000000000000000000000000000000000000000000000000000000000000000000,
    1146000000000000000000000000000000000000000000000000000000000000000000000000000,
    33560000000000000000000000000000000000000000000000000000000000000000000000000,
    34330000000000000000000000000000000000000000000000000000000000000000000000000,
    126200000000000000000000000000000000000000000000000000000000000000000000000000,
    4651000000000000000000000000000000000000000000000000000000000000000000000000,
    4499000000000000000000000000000000000000000000000000000000000000000000000000,
    3773000000000000000000000000000000000000000000000000000000000000000000000000,
    3216000000000000000000000000000000000000000000000000000000000000000000000000,
    134700000000000000000000000000000000000000000000000000000000000000000000000,
    623500000000000000000000000000000000000000000000000000000000000000000000000,
    353900000000000000000000000000000000000000000000000000000000000000000000000,
    18680000000000000000000000000000000000000000000000000000000000000000000000,
    12620000000000000000000000000000000000000000000000000000000000000000000000,
    1751000000000000000000000000000000000000000000000000000000000000000000000],
   [63360000000000000000000000000000000000000000000000000000000000000000,
    7827000000000000000000000000000000000000000000000000000000000000000000,
    8527000000000000000000000000000000000000000000000000000000000000000000,
    1053000000000000000000000000000000000000000000000000000000000000000000000]⟩,
  ⟨[171600000000000000000000000000000000000000000000000000000000000000000000000000000000,
    1801000000000000000000000000000000000000000000000000000000000000000000000000000000,
    2190000000000000000000000000000000000000000000000000000000000000000000000000000000,
    928800000000000000000000000000000000000000000000000000000000000000000000000000000,
    844500000000000000000000000000000000000000000000000000000000000000000000000000000,
    22990000000000000000000000000000000000000000000000000000000000000000000000000000,
    4395000000000000000000000000000000000000000000000000000000000000000000000000000,
    11860000000000000000000000000000000000000000000000000000000000000000000000000000,
    8779000000000000000000000000000000000000000000000000000000000000000000000000000,
    5876000000000000000000000000000000000000000000000000000000000000000000000000000,
    4571000000000000000000000000000000000000000000000000000000000000000000000000000,
    56110000000000000000000000000000000000000000000000000000000000000000000000000,
    61090000000000000000000000000000000000000000000000000000000000000000000000000,
    21160000000000000000000000000000000000000000000000000000000000000000000000000,
    31810000000000000000000000000000000000000000000000000000000000000000000000000,
    147300000000000000000000000000000000000000000000000000000000000000000000000],
   [50700000000000000000000000000000000000000000000000000000000000000000000000,
    9701000000000000000000000000000000000000000000000000000000000000000000000,
    10550000000000000000000000000000000000000000000000000000000000000000000000,
    2018000000000000000000000000000000000000000000000000000000000000000000000]⟩]

/-- The cells and their band pieces. -/
def tidaTree : BoxTree (List PieceCert) :=
  (.leaf [(PieceCert.mk (5063318649/625000000 : ℚ) (some 9) 0
      [(1/10000 : ℚ), (327/25000 : ℚ), (1257/50000 : ℚ), (989/25000 : ℚ)]
      [(1/10000 : ℚ), (291/6250000000000 : ℚ), (1/10000 : ℚ), (1/10000 : ℚ)]
      [9732000000000000000000000000000000000000000000000000000000000000000,
    10600000000000000000000000000000000000000000000000000000000000000000, (1/10000 : ℚ),
    (1/10000 : ℚ)]
      [(2033/25000 : ℚ), (1789/20000 : ℚ), (1013/10000 : ℚ), (72/625 : ℚ)]
      [(6537/1000000000 : ℚ), (3561/500000000 : ℚ), (1/10000 : ℚ), (1/10000 : ℚ)]
      [0, 0, 0, 0] [.lowerBound, .lowerBound, .lowerBound, .lowerBound]),
    (PieceCert.mk 9 (some 1000) 1
      [(1/10000 : ℚ), (629/50000 : ℚ), (491/20000 : ℚ), (389/10000 : ℚ)]
      [(1/10000 : ℚ), (3007/50000000000000 : ℚ), (1/10000 : ℚ), (1/10000 : ℚ)]
      [11070000000000000000000000000000000000000000000000000000000000000000,
    12060000000000000000000000000000000000000000000000000000000000000000, (1/10000 : ℚ),
    (1/10000 : ℚ)]
      [(8067/100000 : ℚ), (4397/50000 : ℚ), (1017/10000 : ℚ), (571/5000 : ℚ)]
      [(743/100000000 : ℚ), (4047/500000000 : ℚ), (1/10000 : ℚ), (1/10000 : ℚ)]
      [0, 0, 0, 0] [.lowerBound, .lowerBound, .lowerBound, .lowerBound]),
    (PieceCert.mk 1000 (none) 2
      [(1/10000 : ℚ), (5281/1000000 : ℚ), (2/125 : ℚ), (2929/100000 : ℚ)]
      [(1/10000 : ℚ), (2421/100000000 : ℚ), (1/10000 : ℚ), (1/10000 : ℚ)]
      [13990000000000000000000000000000000000000000000000000000000000000000000,
    15180000000000000000000000000000000000000000000000000000000000000000000, (1/10000 : ℚ),
    (1/10000 : ℚ)]
      [(1763/25000 : ℚ), (857/12500 : ℚ), (1051/10000 : ℚ), (1051/10000 : ℚ)]
      [(4723/1000000 : ℚ), (2563/500000 : ℚ), (1/10000 : ℚ), (1/10000 : ℚ)]
      [0, 0, 0, 0] [.lowerBound, .lowerBound, .lowerBound, .lowerBound])])

/-- `u₀ = (ω₀ / 10 ^ 7)²` with `ω₀ = 28462800 rad/s ≤ 2π · 4.53 MHz`. -/
def tidaU0 : ℚ := 5063318649 / 625000000

/-- **The face check** (`decide +kernel`): the one cell of `tidaTree` is accepted on
`[ω₀, ∞)`. -/
theorem tida_check :
    boxCheck tidaBox (tidaN0.mul tidaD) (tidaD0.mul tidaN) 5556 tidaU0 tidaW tidaTree = true := by
  decide +kernel

/-! ### The model at a capacitor vector -/

/-- The value of the polynomial variable `j` at the capacitor vector `q` (coordinates `0`–`3`:
`C8`, `C9`, `C12`, `C13` in nF). -/
noncomputable def tidaVal (q : ℕ → ℝ) (j : ℕ) : ℝ :=
  q (tidaBox.vars.getD j ⟨0, 0⟩).coord - (tidaBox.vars.getD j ⟨0, 0⟩).shift

/-- **The hand-derived model** of the transfer function of the flattened board from the generator
to `voB`, with the resistors at the fast vertex of the BOM box and the capacitors `q`, at the
complex frequency `s` in rad/s: `N (s / 10 ^ 7, q) / D (s / 10 ^ 7, q)` with the hand-derived
polynomials `tidaN` and `tidaD`. It equals the netlist's transfer function only at the fast vertex
(`fast_transferFunction`). -/
noncomputable def tidaH (q : ℕ → ℝ) (s : ℂ) : ℂ :=
  tidaN.eval (tidaVal q) (s / 10 ^ 7) / tidaD.eval (tidaVal q) (s / 10 ^ 7)

/-- The lower ends of the capacitor box (nF): `C8`, `C9`, `C12`, `C13` at `-5 %`. -/
def capLo : List ℚ := [19 / 2000, 19 / 2000, 513 / 2000, 513 / 2000]

/-- The upper ends of the capacitor box (nF): `C8`, `C9`, `C12`, `C13` at `+5 %`. -/
def capHi : List ℚ := [21 / 2000, 21 / 2000, 567 / 2000, 567 / 2000]

/-- The capacitor vector `q` lies in the BOM box: `C8`, `C9`, `C12`, `C13` within `5 %` of their
nominal values `10 pF`, `10 pF`, `270 pF`, `270 pF` (C0G, BOM TIDRZ56). -/
def InCapBox (q : ℕ → ℝ) : Prop := ∀ i < 4, (capLo.getD i 0 : ℝ) ≤ q i ∧ q i ≤ capHi.getD i 0

theorem box_ends : ∀ i < 4, tidaBox.at0.getD i 0 = capLo.getD i 0 ∧
    tidaBox.at1.getD i 0 = capHi.getD i 0 := by
  decide +kernel

theorem vars_coord : ∀ x ∈ tidaBox.vars, x.coord < 4 := by decide +kernel

theorem lo_lt_hi : ∀ i < 4, capLo.getD i 0 < capHi.getD i 0 := by decide +kernel

/-- The box coordinates of a capacitor vector. -/
noncomputable def tOf (q : ℕ → ℝ) (i : ℕ) : ℝ :=
  (q i - tidaBox.at0.getD i 0) / (tidaBox.at1.getD i 0 - tidaBox.at0.getD i 0)

theorem tOf_mem {q : ℕ → ℝ} (hq : InCapBox q) : ∀ i < tidaBox.m, 0 ≤ tOf q i ∧ tOf q i ≤ 1 := by
  intro i hi
  have hi' : i < 4 := hi
  obtain ⟨h1, h2⟩ := hq i hi'
  have hlh : (capLo.getD i 0 : ℝ) < capHi.getD i 0 := by exact_mod_cast lo_lt_hi i hi'
  obtain ⟨hf, hs⟩ := box_ends i hi'
  simp only [tOf, hf, hs]
  constructor
  · exact div_nonneg (by linarith) (by linarith)
  · rw [div_le_one (by linarith)]; linarith

theorem val_tOf (q : ℕ → ℝ) : tidaBox.val (tOf q) = tidaVal q := by
  funext j
  have hc : (tidaBox.vars.getD j ⟨0, 0⟩).coord < 4 := by
    rw [List.getD_eq_getElem?_getD]
    cases h : tidaBox.vars[j]? with
    | none => simp
    | some x => simpa using vars_coord x (List.mem_of_getElem? h)
  simp only [BoxSpec.val, tidaVal, tOf]
  generalize (tidaBox.vars.getD j ⟨0, 0⟩).coord = c at hc ⊢
  have hl : (capLo.getD c 0 : ℝ) < capHi.getD c 0 := by exact_mod_cast lo_lt_hi c hc
  have hne : (tidaBox.at1.getD c 0 : ℝ) - tidaBox.at0.getD c 0 ≠ 0 := by
    obtain ⟨hf, hs⟩ := box_ends c hc
    rw [hf, hs]; intro h; linarith
  field_simp
  ring

/-! ### The DC values -/

/-- `tidaN0` is `N (0)`, at every `s`. -/
theorem n0_eq (q : ℕ → ℝ) (z : ℂ) : tidaN0.eval (tidaVal q) z = tidaN.eval (tidaVal q) 0 := by
  rw [ParPoly.eval_zero', show tidaN.constTerms = [([],
    9458962082598145594008364993695600000)] by decide +kernel]
  simp [ParPoly.eval, tidaN0, ofCoeffList_cons]

/-- `tidaD0` is `D (0)`, at every `s`. -/
theorem d0_eq (q : ℕ → ℝ) (z : ℂ) : tidaD0.eval (tidaVal q) z = tidaD.eval (tidaVal q) 0 := by
  rw [ParPoly.eval_zero', show tidaD.constTerms = [([],
    110450369180526871950606234286500000)] by decide +kernel]
  simp [ParPoly.eval, tidaD0, ofCoeffList_cons]

theorem d0_ne_zero (q : ℕ → ℝ) : tidaD.eval (tidaVal q) 0 ≠ 0 := by
  rw [ParPoly.eval_zero', show tidaD.constTerms = [([],
    110450369180526871950606234286500000)] by decide +kernel]
  norm_num

/-! ### The face theorem -/

theorem two_pi_bound {f : ℝ} (hf : 4530000 ≤ f) :
    ((5063318649 / 625000000 : ℚ) : ℝ) ≤ (2 * Real.pi * f / 10 ^ 7) ^ 2 := by
  have hpi := Real.pi_gt_d6
  have h1 : (2.84628 : ℝ) ≤ 2 * Real.pi * f / 10 ^ 7 := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith
  have : ((5063318649 / 625000000 : ℚ) : ℝ) = 2.84628 ^ 2 := by norm_num
  rw [this]
  exact pow_le_pow_left₀ (by norm_num) h1 2

/-- **The stop band relative to DC on the capacitor face of the BOM box** (`50 Ω` generator, the
model `tidaH`, resistors at the fast vertex): for every capacitor vector in the box and every
`f ≥ 4.53 MHz`, the denominator vanishes neither at `0` nor at `2π f i`, and
`5556 ‖H (2π f i)‖² < ‖H 0‖²`. -/
theorem tida_face {q : ℕ → ℝ} (hq : InCapBox q) {f : ℝ} (hf : 4530000 ≤ f) :
    tidaD.eval (tidaVal q) 0 ≠ 0 ∧
      tidaD.eval (tidaVal q) (((2 * Real.pi * f : ℝ) : ℂ) * I / 10 ^ 7) ≠ 0 ∧
      5556 * ‖tidaH q (((2 * Real.pi * f : ℝ) : ℂ) * I)‖ ^ 2 < ‖tidaH q 0‖ ^ 2 := by
  set ω : ℝ := 2 * Real.pi * f / 10 ^ 7
  have hz : ((2 * Real.pi * f : ℝ) : ℂ) * I / 10 ^ 7 = (ω : ℂ) * I := by
    simp only [ω]; push_cast; ring
  have key := boxCheck_sound tida_check (tOf_mem hq) (two_pi_bound hf)
  rw [val_tOf, ParPoly.eval_mul, ParPoly.eval_mul, normSq_mul, normSq_mul, n0_eq, d0_eq] at key
  have hD0 := d0_ne_zero q
  set Nz := tidaN.eval (tidaVal q) ((ω : ℂ) * I)
  set Dz := tidaD.eval (tidaVal q) ((ω : ℂ) * I)
  set N0 := tidaN.eval (tidaVal q) 0
  set D0 := tidaD.eval (tidaVal q) 0
  have hb : 0 < normSq D0 := normSq_pos.2 hD0
  have hDz : Dz ≠ 0 := by
    intro h
    rw [h, normSq_zero, mul_zero] at key
    have := mul_nonneg (normSq_nonneg D0) (normSq_nonneg Nz)
    push_cast at key
    linarith
  have hDzp : 0 < normSq Dz := normSq_pos.2 hDz
  refine ⟨hD0, by rw [hz]; exact hDz, ?_⟩
  have h1 : ‖tidaH q (((2 * Real.pi * f : ℝ) : ℂ) * I)‖ ^ 2 = normSq Nz / normSq Dz := by
    rw [tidaH, hz, norm_div, div_pow, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  have h2 : ‖tidaH q 0‖ ^ 2 = normSq N0 / normSq D0 := by
    rw [tidaH, zero_div, norm_div, div_pow, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  rw [h1, h2, ← mul_div_assoc, div_lt_div_iff₀ hDzp hb]
  push_cast at key
  linarith

/-- `10 ^ (37.447 / 10) ≤ 5556`. -/
theorem db_5556 : (10 : ℝ) ^ (((37447 / 1000 : ℚ) : ℝ) / 10) ≤ (5556 : ℚ) :=
  (dbGe_eq_true_iff.1 (by decide +kernel : dbGe 5556 (37447 / 1000) = true)).2

/-- **The attenuation relative to DC is more than `37.447 dB` on `[4.53 MHz, ∞)` for every
capacitor vector in the BOM box**, with the resistors at the fast vertex (`50 Ω` generator, the
model `tidaH`). -/
theorem tida_face_db {q : ℕ → ℝ} (hq : InCapBox q) {f : ℝ} (hf : 4530000 ≤ f) :
    (10 : ℝ) ^ (((37447 / 1000 : ℚ) : ℝ) / 20) * ‖tidaH q (((2 * Real.pi * f : ℝ) : ℂ) * I)‖ <
      ‖tidaH q 0‖ := by
  obtain ⟨-, -, h⟩ := tida_face hq hf
  have hdb := db_5556
  have hsq : ((10 : ℝ) ^ (((37447 / 1000 : ℚ) : ℝ) / 20)) ^ 2 =
      (10 : ℝ) ^ (((37447 / 1000 : ℚ) : ℝ) / 10) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  refine (pow_lt_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
  rw [mul_pow, hsq]
  have h0 := sq_nonneg ‖tidaH q (((2 * Real.pi * f : ℝ) : ℂ) * I)‖
  push_cast at hdb
  nlinarith

/-! ### The fast vertex attains the bound -/

/-- The capacitors of the fast vertex of the BOM box: all at `-5 %` (the `at0` ends of
`tidaBox`). With the resistors of the model, this is the fast corner of #10365. -/
noncomputable def qFast (i : ℕ) : ℝ := tidaBox.at0.getD i 0

/-- The frame of the fast vertex, with zero widths. -/
def fastFrame : Frame := tidaBox.frame (fun _ => 0) (fun _ => 0)

theorem tidaVal_fast : tidaVal qFast = fastFrame.val (fun _ => 0) := by
  funext j
  simp [tidaVal, qFast, Frame.val, fastFrame, BoxSpec.frame]

theorem fast_mem : InCapBox qFast := fun i hi => by
  have h : (capLo.getD i 0 : ℝ) < capHi.getD i 0 := by exact_mod_cast lo_lt_hi i hi
  obtain ⟨hf, -⟩ := box_ends i hi
  simp only [qFast, hf]
  constructor <;> linarith

/-- The witness check at the fast vertex: with `n`, `d` the coefficient lists of `N` and `D` there,
the squared gain at `σ₀ = 2.8462896` relative to DC is at least `10 ^ (-37.449 / 10)`. -/
def fastWitness : Bool :=
  let n := taylor0 fastFrame tidaN
  let d := taylor0 fastFrame tidaD
  let u : ℚ := (28462896 / 10 ^ 7) ^ 2
  let nN := Cslib.RealRoot.evalAt (sqAbsImag n) u
  let nD := Cslib.RealRoot.evalAt (sqAbsImag d) u
  decide (0 < nD) && decide (n.headD 0 ≠ 0) && decide (d.headD 0 ≠ 0) &&
    (tidaN.all fun t => t.vars.all fun j => decide (0 ≤ fastFrame.a j)) &&
    (tidaD.all fun t => t.vars.all fun j => decide (0 ≤ fastFrame.a j)) &&
    dbGe (nN * (d.headD 0) ^ 2 / (nD * (n.headD 0) ^ 2)) (-(37449 / 1000))

theorem fastWitness_eq : fastWitness = true := by decide +kernel

theorem eval_fast (P : ParPoly)
    (hP : P.all (fun t => t.vars.all fun j => decide (0 ≤ fastFrame.a j)))
    (z : ℂ) : P.eval (tidaVal qFast) z = aeval z (ofCoeffList (taylor0 fastFrame P)) := by
  rw [tidaVal_fast]
  refine eval_eq_taylor0 fastFrame P (fun j => by simp [fastFrame, BoxSpec.frame]) ?_ _ z
  intro t ht j hj
  simp only [List.all_eq_true, decide_eq_true_eq] at hP
  exact hP t ht j hj

/-- **The bound is attained to within `0.002 dB`**: at the fast vertex and the exact frequency
`f₀ = 28462896 / (2π) Hz ≈ 4.530010 MHz ≥ 4.53 MHz`, the attenuation relative to DC is at most
`37.449 dB`. -/
theorem tida_fast_witness :
    InCapBox qFast ∧ 4530000 ≤ 28462896 / (2 * Real.pi) ∧
      ‖tidaH qFast 0‖ ≤ (10 : ℝ) ^ (((37449 / 1000 : ℚ) : ℝ) / 20) *
        ‖tidaH qFast ((28462896 : ℝ) * I)‖ := by
  refine ⟨fast_mem, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_d4]
  have h := fastWitness_eq
  simp only [fastWitness, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hD, hn0⟩, hd0⟩, hN⟩, hDp⟩, hdb⟩ := h
  set n := taylor0 fastFrame tidaN
  set d := taylor0 fastFrame tidaD
  set u : ℚ := (28462896 / 10 ^ 7) ^ 2
  set nN := Cslib.RealRoot.evalAt (sqAbsImag n) u
  set nD := Cslib.RealRoot.evalAt (sqAbsImag d) u
  have hz : ((28462896 : ℝ) : ℂ) * I / 10 ^ 7 = (((28462896 / 10 ^ 7 : ℚ) : ℝ) : ℂ) * I := by
    push_cast; ring
  have hu : (((28462896 / 10 ^ 7 : ℚ) : ℝ)) ^ 2 = ((u : ℚ) : ℝ) := by simp only [u]; push_cast; ring
  have eN : normSq (tidaN.eval (tidaVal qFast) (((28462896 : ℝ) : ℂ) * I / 10 ^ 7)) = nN := by
    rw [eval_fast tidaN hN, hz, normSq_eq_ev, hu, ev, Cslib.RealRoot.aeval_ratCast]
  have eD : normSq (tidaD.eval (tidaVal qFast) (((28462896 : ℝ) : ℂ) * I / 10 ^ 7)) = nD := by
    rw [eval_fast tidaD hDp, hz, normSq_eq_ev, hu, ev, Cslib.RealRoot.aeval_ratCast]
  have e0N : tidaN.eval (tidaVal qFast) (0 / 10 ^ 7) = ((n.headD 0 : ℚ) : ℂ) := by
    rw [zero_div, eval_fast tidaN hN, aeval_zero_ofCoeffList, eq_ratCast]
  have e0D : tidaD.eval (tidaVal qFast) (0 / 10 ^ 7) = ((d.headD 0 : ℚ) : ℂ) := by
    rw [zero_div, eval_fast tidaD hDp, aeval_zero_ofCoeffList, eq_ratCast]
  have hnDpos : (0 : ℝ) < nD := by exact_mod_cast hD
  have hd0' : ((d.headD 0 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hd0
  have hn0' : ((n.headD 0 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hn0
  have h1 : ‖tidaH qFast ((28462896 : ℝ) * I)‖ ^ 2 = (nN : ℝ) / nD := by
    rw [tidaH, norm_div, div_pow, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, eN, eD]
  have h2 : ‖tidaH qFast 0‖ ^ 2 = ((n.headD 0 : ℚ) : ℝ) ^ 2 / ((d.headD 0 : ℚ) : ℝ) ^ 2 := by
    rw [tidaH, e0N, e0D, norm_div, div_pow, ← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have hr := (dbGe_eq_true_iff.1 hdb).2
  push_cast at hr
  set a : ℝ := (37449 / 1000 : ℝ) / 10
  have hpow : (10 : ℝ) ^ a * (10 : ℝ) ^ (-(37449 / 1000 : ℝ) / 10) = 1 := by
    rw [← Real.rpow_add (by norm_num)]
    rw [show a + -(37449 / 1000 : ℝ) / 10 = 0 by simp only [a]; ring, Real.rpow_zero]
  have hA : 0 < (10 : ℝ) ^ a := by positivity
  set X : ℝ := (n.headD 0 : ℝ) ^ 2 / (d.headD 0 : ℝ) ^ 2
  have hX : 0 ≤ X := by positivity
  have key : X ≤ (10 : ℝ) ^ a * ((nN : ℝ) / nD) := by
    have h3 : X * (10 : ℝ) ^ (-(37449 / 1000 : ℝ) / 10) ≤ (nN : ℝ) / nD := by
      calc X * (10 : ℝ) ^ (-(37449 / 1000 : ℝ) / 10)
          ≤ X * ((nN : ℝ) * (d.headD 0 : ℝ) ^ 2 / ((nD : ℝ) * (n.headD 0 : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hr hX
        _ = (nN : ℝ) / nD := by simp only [X]; field_simp
    calc X = (10 : ℝ) ^ a * (X * (10 : ℝ) ^ (-(37449 / 1000 : ℝ) / 10)) := by
            rw [mul_comm X, ← mul_assoc, hpow, one_mul]
      _ ≤ (10 : ℝ) ^ a * ((nN : ℝ) / nD) := mul_le_mul_of_nonneg_left h3 hA.le
  have hsq : ((10 : ℝ) ^ (((37449 / 1000 : ℚ) : ℝ) / 20)) ^ 2 = (10 : ℝ) ^ a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    simp only [a]; push_cast; ring_nf
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, hsq, h1, h2]
  exact key

/-! ### The link to the netlist at the fast vertex -/

/-- The coefficient list in `s` of `c (s / 10 ^ 7)`. -/
def sScale : List ℚ → List ℚ
  | [] => []
  | a :: l => a :: CoeffList.smul (1 / 10 ^ 7) (sScale l)

theorem aeval_sScale (l : List ℚ) (s : ℂ) :
    aeval s (ofCoeffList (sScale l)) = aeval (s / 10 ^ 7) (ofCoeffList l) := by
  induction l with
  | nil => simp [sScale]
  | cons a l ih =>
    simp only [sScale, ofCoeffList_cons, map_add, map_mul, aeval_C, aeval_X,
      CoeffList.ofCoeffList_smul, ih, eq_ratCast]
    push_cast
    ring

/-- The link check: the resolvent of the fast corner's realization (#10365) and the identity
`N (s / 10 ^ 7) χ (s) = D (s / 10 ^ 7) ν (s)` between the model at the fast vertex and its transfer
function `ν / χ`. -/
def fastLink : Bool :=
  fastBoardLTI.resolventOk &&
    (CoeffList.mul (sScale (taylor0 fastFrame tidaN)) fastBoardLTI.charCoeffs ==
      CoeffList.mul (sScale (taylor0 fastFrame tidaD)) (fastBoardLTI.numCoeffs 0 0))

theorem fastLink_eq : fastLink = true := by decide +kernel

/-- **The model is the netlist at the fast vertex.** Where the characteristic polynomial of the
checked realization of #10365's fast corner text (`fastBoardText`) and the model's denominator do
not vanish, the transfer function of that realization from the generator to `voB` equals
`tidaH qFast`. -/
theorem fast_transferFunction {s : ℂ}
    (hχ : aeval s (ofCoeffList fastBoardLTI.charCoeffs) ≠ 0)
    (hD : tidaD.eval (tidaVal qFast) (s / 10 ^ 7) ≠ 0) :
    (fastBoardParsed.netlist.sparseRealization fastBoardCert.dec fastBoardCert.real
      fastBoardParsed.probes).transferFunction s 0 0 = tidaH qFast s := by
  have h := fastLink_eq
  simp only [fastLink, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hc, he⟩ := h
  have hP := fastWitness_eq
  simp only [fastWitness, Bool.and_eq_true, decide_eq_true_eq] at hP
  rw [fastBoard_realization]
  change LTISystem.transferFunction (n := Fin 10) (m := Fin 1) (p := Fin 1)
    fastBoardLTI.toSystem s 0 0 = _
  have eN := eval_fast tidaN hP.1.1.2 (s / 10 ^ 7)
  have eD := eval_fast tidaD hP.1.2 (s / 10 ^ 7)
  rw [fastBoardLTI.transferFunction_apply_eq hc hχ, tidaH, eN, eD]
  rw [eD] at hD
  have e := congrArg (fun l => aeval s (ofCoeffList l)) he
  simp only [CoeffList.ofCoeffList_mul, map_mul, aeval_sScale] at e
  rw [div_eq_div_iff hχ hD]
  have e2 : aeval s (ofCoeffList (fastBoardLTI.numCoeffs 0 0)) *
      aeval (s / 10 ^ 7) (ofCoeffList (taylor0 fastFrame tidaD)) =
      aeval (s / 10 ^ 7) (ofCoeffList (taylor0 fastFrame tidaN)) *
        aeval s (ofCoeffList fastBoardLTI.charCoeffs) := by
    rw [e]; ring
  exact e2

end CslibFrontierTests.TIDA060021CapacitorBox
