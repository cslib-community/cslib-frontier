/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

public import CslibFrontierTests.TIDA060021ToleranceSlowBoard

/-! # TIDA-060021 slow BOM corner (`50 Ω` generator): resolvent and frequency checks

Factored resolvent check, algebraic DC gain, and stop-band gain-band checks
for `slowBoardLTI`.
-/

namespace CslibFrontierTests.TIDA060021Tolerance

open Set Matrix Real Cslib.LinearAlgebra Cslib.RealRoot Cslib.Electrical Cslib.Electrical.Text
open CslibFrontierTests.TIDA060021 CslibFrontierTests.TIDA060021Board

/-- The stop-band gain bands of `slowBoardLTI`. -/
def slowBoardBands : List GainBand := [
  ⟨4530000, some 5000000, (13563/25000 : ℚ), (40527/50000 : ℚ)⟩,
  ⟨5000000, some 6000000, (25953/100000 : ℚ), (54309/100000 : ℚ)⟩,
  ⟨6000000, some 8000000, (40763/500000 : ℚ), (25981/100000 : ℚ)⟩,
  ⟨8000000, some 12000000, (16093/1000000 : ℚ), (20403/250000 : ℚ)⟩,
  ⟨12000000, some 20000000, (331/156250 : ℚ), (16111/1000000 : ℚ)⟩,
  ⟨20000000, some 50000000, (57289/1000000000 : ℚ), (21207/10000000 : ℚ)⟩,
  ⟨50000000, some 100000000, (3977/2000000000 : ℚ), (1147/20000000 : ℚ)⟩,
  ⟨100000000, none, 0, (19913/10000000000 : ℚ)⟩]
/-- Characteristic polynomial of `slowBoardLTI`. -/
private def slowBoardChi : List ℚ := [
    ((8546454249823975462647588814375 * 10 ^ 102) / (15514603317091 * 10 ^ 40 +
      130752158128297130856018804825121117757) : ℚ),
    ((2280572144297844319924221454600855895125 * 10 ^ 89) / (1194624455416008 * 10 ^ 40 +
      67916175878879075913447971534326067289) : ℚ),
    (((7336 * 10 ^ 40 + 8563493771877081588733211384252695386175) * 10 ^ 76) / (24380090926857 *
      10 ^ 40 + 3062610534201609777059458121868047470761) : ℚ),
    (((10050986220 * 10 ^ 40 + 3770103795693447689408502953110432589774) * 10 ^ 64) /
      (398208151805336 * 10 ^ 40 + 22638725292959691971149323844775355763) : ℚ),
    (((16542870661024888 * 10 ^ 40 + 7851700252206630604235139940475121127704) * 10 ^ 50) /
      (132736050601778 * 10 ^ 40 + 6674212908430986563990383107948258451921) : ℚ),
    (((221408636170799516 * 10 ^ 40 + 5223720846658218889822918679388920980302) * 10 ^ 40) /
      (18962292943111 * 10 ^ 40 + 2382030415490140937712911872564036921703) : ℚ),
    (((46611026917693366500 * 10 ^ 40 + 479483556974095281336610253606548299925) * 10 ^ 28) /
      (902966330624 * 10 ^ 40 + 3446763353118578139891091041550668424843) : ℚ),
    (((64279821189727061678 * 10 ^ 40 + 1644454571181983932789679838473844549375) * 10 ^ 17) /
      (4777599632 * 10 ^ 40 + 9330406155307505704443868206569051155687) : ℚ),
    (((49605658548449991 * 10 ^ 40 + 1699079014395004618603957375316678644075) * 10 ^ 10) /
      (227504744 * 10 ^ 40 + 4253828864538452652592565152693764340747) : ℚ),
    (((6 * 10 ^ 40 + 6911644733949097433903881961942731402099) * 10 ^ 6) /
      31928310080865424760579572016504558313 : ℚ),
    (1 : ℚ)]

/-- Transfer-function numerator of `slowBoardLTI`. -/
private def slowBoardNum : List ℚ := [
    ((535792662718979745271995023825 * 10 ^ 104) / (1050681139328 * 10 ^ 40 +
      633305115370166120559290631461331861097) : ℚ),
    ((75447765404009773732634192604159065 * 10 ^ 92) / (24380090926857 * 10 ^ 40 +
      3062610534201609777059458121868047470761) : ℚ),
    (((111 * 10 ^ 40 + 9023761574467895195669476324686686197475) * 10 ^ 76) / (24380090926857 * 10
      ^ 40 + 3062610534201609777059458121868047470761) : ℚ),
    (-((6258 * 10 ^ 40 + 4175334465826795202363625677303538800875) * 10 ^ 65) / (24380090926857 *
      10 ^ 40 + 3062610534201609777059458121868047470761) : ℚ),
    (-((22811478 * 10 ^ 40 + 3189153277535316590715122463396114359375) * 10 ^ 52) / (2216371902441
      * 10 ^ 40 + 5732964594018328161550859829260731588251) : ℚ),
    (-((11978 * 10 ^ 40 + 4741023742657948227098013721840826010125) * 10 ^ 46) / (1160956710802 *
      10 ^ 40 + 7288695739723886179859974196279430831941) : ℚ),
    (((15 * 10 ^ 40 + 6276746320169970354180219612163799895275) * 10 ^ 38) / (55283652895 * 10 ^
      40 + 3680414082843994579993332104584734801521) : ℚ),
    ((3736927595282284836359638939 * 10 ^ 34) / (48 * 10 ^ 40 +
      8790499027968787659712668000668283213717) : ℚ),
    ((2555341606456811 * 10 ^ 28) / 432164192174841657005944961054409 : ℚ)]

/-- Precomputed gain numerator `sqAbsImag slowBoardNum` in `u = ω²`. -/
private def slowBoardGainNum : List ℚ := [
    (((28707377742349438780 * 10 ^ 40 + 3660129843283195115916142235562317630625) * 10 ^ 208) /
      ((1103930856539717228639615 * 10 ^ 40 + 8793355556637972420561126166621399652732) * 10 ^ 40
      + 3987522859726203879518050477221702043409) : ℚ),
    (((14258488239494930890608677154005040 * 10 ^ 40 + 4135346340200626250598688353197000982625) *
      10 ^ 181) / ((29125052846489667386759338381 * 10 ^ 40 +
      8927951006427921558908434632249135983885) * 10 ^ 40 +
      7672241742548226952461171171888346036929) : ℚ),
    ((((770598 * 10 ^ 40 + 2143568712931635372270157735327114112980) * 10 ^ 40 +
      6218275012377409757325713410103434905625) * 10 ^ 152) / ((29125052846489667386759338381 * 10
      ^ 40 + 8927951006427921558908434632249135983885) * 10 ^ 40 +
      7672241742548226952461171171888346036929) : ℚ),
    ((((2040414867 * 10 ^ 40 + 9607449938955686369848447291504259576676) * 10 ^ 40 +
      3443187572222206136053203559900616328125) * 10 ^ 129) / ((594388833601829946668557926 * 10 ^
      40 + 1610774510335263705283845604739778285385) * 10 ^ 40 +
      4238209015154045448009411656569149919121) : ℚ),
    ((((119578061375868 * 10 ^ 40 + 437121049706215984402347293757848542363) * 10 ^ 40 +
      7309806621736822312028539966377685546875) * 10 ^ 104) / ((3178549912309251051703518 * 10 ^
      40 + 3217169917167568255108469762592191327729) * 10 ^ 40 +
      3338172240722748906139087762869353742883) : ℚ),
    ((((958496285 * 10 ^ 40 + 4068861778908417721016976488423712648730) * 10 ^ 40 +
      262380733987858372913660997648196953125) * 10 ^ 91) / ((1347820484357891035529609 * 10 ^ 40
      + 8098890645148152525408806906133196776157) * 10 ^ 40 +
      3365619521576313028226778711239385827481) : ℚ),
    ((((1346 * 10 ^ 40 + 44852200910719590804051534140837640932) * 10 ^ 40 +
      3332530679623911004722939877797847325625) * 10 ^ 76) / ((3056282277455535227958 * 10 ^ 40 +
      2988886373345007148583693439696447158222) * 10 ^ 40 +
      5789944715468427013669448477803263913441) : ℚ),
    (((5977818412509706 * 10 ^ 40 + 8343427442091169763067448620163328363605) * 10 ^ 67) / ((2389
      * 10 ^ 40 + 1615194001075635401424746049006059125773) * 10 ^ 40 +
      611846226306360159136365735921496956089) : ℚ),
    ((6529770725689275544965608289721 * 10 ^ 56) / (18676588899813347088640029 * 10 ^ 40 +
      1605684769728198015993364439769058339281) : ℚ)]

/-- Precomputed gain denominator `sqAbsImag slowBoardChi` in `u = ω²`. -/
private def slowBoardGainDen : List ℚ := [
    (((7304188024433429118931 * 10 ^ 40 + 1387987485490088190717005003618206640625) * 10 ^ 204) /
      ((240702916086691466006275523 * 10 ^ 40 + 8172958272780396045941392021754125090775) * 10 ^
      40 + 9154316047459076255805464224561060711049) : ℚ),
    (((46935738150742432021658872922114979906 * 10 ^ 40 +
      3703840359512130882511906418196258359375) * 10 ^ 178) / ((1427127589477993701951207580712 *
      10 ^ 40 + 7469599314968156386513296980207663210402) * 10 ^ 40 +
      5939845384863120670597387422528955809521) : ℚ),
    ((((93456273 * 10 ^ 40 + 3381841878083011219909455749585387748989) * 10 ^ 40 +
      2629283035643676197666178168976308820625) * 10 ^ 152) / ((11794442888247881834307500667 * 10
      ^ 40 + 474955366239406251128209065952129448019) * 10 ^ 40 +
      8561486325494736534467747003491974841401) : ℚ),
    (-(((18549036761688848 * 10 ^ 40 + 6796315982474868395482223062312151772887) * 10 ^ 40 +
      2292095598932324203422055831400746391592) * 10 ^ 129) / ((2687622579054602075237679059 * 10
      ^ 40 + 7226873068389770539334299994313008781940) * 10 ^ 40 +
      4945272778502567082242179637330563005291) : ℚ),
    ((((525598738049376009676738877708098 * 10 ^ 40 + 2145280634559807827182778355948024388077) *
      10 ^ 40 + 8278950247748654212795307339095571714848) * 10 ^ 100) /
      ((52856577388073840813007688174 * 10 ^ 40 + 5461837011665487273574566554822506044829) * 10 ^
      40 + 7257031310550485950762866200834405770723) : ℚ),
    ((((17952049956068982096834247055696 * 10 ^ 40 + 2439068299220714744389485380483301213605) *
      10 ^ 40 + 807078425389761143312738256989532424456) * 10 ^ 80) / ((1252852103346223916495003
      * 10 ^ 40 + 1566177483159393810881357097028960688948) * 10 ^ 40 +
      4185386167752507774205379669255038858607) : ℚ),
    ((((45366581777216858579584472716277963102 * 10 ^ 40 +
      6452816195119035159222862549211016355612) * 10 ^ 40 +
      3279505465271787101724260473203352980625) * 10 ^ 56) / ((815348194241193342480875 * 10 ^ 40
      + 701798044595795972160883190129958543601) * 10 ^ 40 +
      3517473537743695535593977245070739574649) : ℚ),
    ((((485190446379359901347058844035204044354 * 10 ^ 40 +
      7489752702190029155548602771266073770036) * 10 ^ 40 +
      3738905114742988605828819187087428515625) * 10 ^ 34) / ((205429124273417319849 * 10 ^ 40 +
      488964927700830384472703674273149397466) * 10 ^ 40 +
      2638830303234503324649935494392811977721) : ℚ),
    ((((6935685206057452993394306477098 * 10 ^ 40 + 5858864468872543405538059728414831860078) * 10
      ^ 40 + 2982622758070544111451432745181068986875) * 10 ^ 20) / ((4705309885096253 * 10 ^ 40 +
      2318433518058766825405631661368200672241) * 10 ^ 40 +
      6332546298135624602105514325465411319819) : ℚ),
    ((((3 * 10 ^ 40 + 1647648429259275434662398940795446055624) * 10 ^ 40 +
      2541277372372354114101927262475432839005) * 10 ^ 11) / (101941698461989270661413763172952104
      * 10 ^ 40 + 648719640636183219773564517107217405969) : ℚ),
    (1 : ℚ)]

private theorem slowBoard_resolvent_coeffs :
    slowBoardLTI.resolventOk = true ∧ slowBoardLTI.charCoeffs = slowBoardChi ∧
      slowBoardLTI.numCoeffs 0 0 = slowBoardNum := by
  decide +kernel

private theorem slowBoard_dc_check :
    slowBoardLTI.dcCheck = true ∧ slowBoardLTI.dcGain =
    [[7633440457501511101878090276/82459328340380121935796299]] := by
  refine ⟨dcCheck_of_resolventOk slowBoard_resolvent_coeffs.1 slowBoard_resolvent_coeffs.2.1
    (by decide +kernel), ?_⟩
  rw [dcGain_of_num_chi (by omega) rfl slowBoard_resolvent_coeffs.2.2
    slowBoard_resolvent_coeffs.2.1]
  decide +kernel

private theorem slowBoard_gainNum_eq : slowBoardLTI.gainNum 0 0 = slowBoardGainNum := by
  rw [RatLTI.gainNum, slowBoard_resolvent_coeffs.2.2]
  decide +kernel

private theorem slowBoard_gainDen_eq : slowBoardLTI.gainDen = slowBoardGainDen := by
  rw [RatLTI.gainDen, slowBoard_resolvent_coeffs.2.1]
  decide +kernel

private theorem slowBoard_rootFree_zero : rootFreeOn slowBoardGainDen 0 none = true := by
  decide +kernel

private theorem slowBoardBands_edges : slowBoardBands.all bandEdgesOk = true := by
  decide +kernel

private theorem slowBoard_bands_nonneg_1 :
    (slowBoardBands.take 2).all
      (bandNonnegOk slowBoardGainNum slowBoardGainDen) = true := by
  decide +kernel

private theorem slowBoard_bands_nonneg_2 :
    ((slowBoardBands.drop 2).take 2).all
      (bandNonnegOk slowBoardGainNum slowBoardGainDen) = true := by
  decide +kernel

private theorem slowBoard_bands_nonneg_3 :
    ((slowBoardBands.drop 4).take 2).all
      (bandNonnegOk slowBoardGainNum slowBoardGainDen) = true := by
  decide +kernel

private theorem slowBoard_bands_nonneg_4 :
    (slowBoardBands.drop 6).all
      (bandNonnegOk slowBoardGainNum slowBoardGainDen) = true := by
  decide +kernel

private theorem slowBoard_bands_nonneg :
    slowBoardBands.all (bandNonnegOk slowBoardGainNum slowBoardGainDen) = true := by
  refine list_all_of_take_drop 2 slowBoard_bands_nonneg_1 ?_
  refine list_all_of_take_drop 2 slowBoard_bands_nonneg_2 ?_
  rw [List.drop_drop]
  refine list_all_of_take_drop 2 slowBoard_bands_nonneg_3 ?_
  rw [List.drop_drop]
  exact slowBoard_bands_nonneg_4

/-- The kernel checks on `slowBoardLTI` in one evaluation: the DC gain and the gain checks of the
stop-band bands `slowBoardBands`. -/
theorem slowBoard_checks :
    (slowBoardLTI.dcCheck = true ∧ slowBoardLTI.dcGain =
    [[7633440457501511101878090276/82459328340380121935796299]]) ∧
      slowBoardBands.all (·.check slowBoardLTI 0) = true :=
  ⟨slowBoard_dc_check,
    List.all_eq_true.2 fun b hb =>
      check_of_bandNonnegOk (G := slowBoardLTI) (j := 0) (N := slowBoardGainNum)
        (Q := slowBoardGainDen) slowBoard_resolvent_coeffs.1 slowBoard_gainNum_eq
        slowBoard_gainDen_eq slowBoard_rootFree_zero
        (List.all_eq_true.1 slowBoardBands_edges b hb)
        (List.all_eq_true.1 slowBoard_bands_nonneg b hb)⟩

/-- The DC gain of the corner `slowBoardText`:
`H 0 = 7633440457501511101878090276/82459328340380121935796299 ≈ 92.5722` (`39.3296 dB`),
exactly. -/
theorem slowBoardGain_zero : slowBoardGain 0 =
    ((7633440457501511101878090276/82459328340380121935796299 : ℚ) : ℝ) :=
  (slowBoardGain_eq 0).trans
    (norm_hzGain_zero slowBoard_checks.1.1 slowBoard_checks.1.2 (by norm_num))

/-- The bands of `slowBoardBands` cover the stop band `[4.53 MHz, ∞)`, and their upper bounds
against the levels. -/
theorem slowBoard_levels :
    coversFrom 4530000 slowBoardBands = true ∧
      slowBoardBands.all (fun b => dbLe (b.hi ^ 2 /
    (7633440457501511101878090276/82459328340380121935796299) ^ 2) (-(823/20))) = true ∧
      slowBoardBands.all (fun b => dbLe (b.hi ^ 2 / 1 ^ 2) (-(91/50))) = true ∧
      slowBoardBands.all (fun b => decide (b.hi ≤
    (7633440457501511101878090276/82459328340380121935796299) / 100)) = true ∧
      slowBoardBands.all (fun b => decide (b.hi ≤ 1)) = true := by
  decide +kernel

/-- **Both stop-band readings hold at this corner** (slow BOM corner, `50 Ω` generator): from
`4.53 MHz` on, the gain is at least `40 dB` below the DC gain and at most unity (`0 dB`) at the
op-amp output. -/
public theorem slowBoard_stopband {f : ℝ} (h : 4530000 ≤ f) :
    slowBoardGain f ≤ slowBoardGain 0 / 100 ∧ slowBoardGain f ≤ 1 := by
  have hf := exists_mem_of_coversFrom slowBoard_levels.1 (by simpa using h)
  have hT : ∀ b ∈ slowBoardBands, b.check slowBoardLTI 0 = true := List.all_eq_true.1
    slowBoard_checks.2
  rw [slowBoardGain_zero, slowBoardGain_eq]
  refine ⟨?_, ?_⟩
  · simpa using norm_le_of_cover hT (List.all_eq_true.1 slowBoard_levels.2.2.2.1) hf
  · simpa using norm_le_of_cover hT (List.all_eq_true.1 slowBoard_levels.2.2.2.2) hf

/-- **The margins at this corner** (slow BOM corner, `50 Ω` generator): from `4.53 MHz` on, the gain
is at least `41.15 dB` below the DC gain and at least `1.82 dB` below unity. -/
theorem slowBoard_stopband_db {f : ℝ} (h : 4530000 ≤ f) :
    slowBoardGain f ≤ (10 : ℝ) ^ (((-(823/20) : ℚ) : ℝ) / 20) * slowBoardGain 0 ∧
      slowBoardGain f ≤ (10 : ℝ) ^ (((-(91/50) : ℚ) : ℝ) / 20) := by
  have hf := exists_mem_of_coversFrom slowBoard_levels.1 (by simpa using h)
  have hT : ∀ b ∈ slowBoardBands, b.check slowBoardLTI 0 = true := List.all_eq_true.1
    slowBoard_checks.2
  rw [slowBoardGain_zero, slowBoardGain_eq]
  refine ⟨?_, ?_⟩
  · exact norm_le_db_of_cover hT (List.all_eq_true.1 slowBoard_levels.2.1) (by norm_num) hf
  · simpa using norm_le_db_of_cover (g₀ := 1) hT (List.all_eq_true.1 slowBoard_levels.2.2.1)
      (by norm_num) hf

end CslibFrontierTests.TIDA060021Tolerance
