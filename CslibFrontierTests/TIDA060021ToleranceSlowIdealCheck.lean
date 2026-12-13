/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

public import CslibFrontierTests.TIDA060021ToleranceSlowIdeal

/-! # TIDA-060021 slow BOM corner (ideal source at J4): resolvent and frequency checks

Factored resolvent check, algebraic DC gain, and stop-band gain-band checks
for `slowIdealLTI`.
-/

namespace CslibFrontierTests.TIDA060021Tolerance

open Set Matrix Real Cslib.LinearAlgebra Cslib.RealRoot Cslib.Electrical Cslib.Electrical.Text
open CslibFrontierTests.TIDA060021 CslibFrontierTests.TIDA060021Board

/-- The stop-band gain bands of `slowIdealLTI`. -/
def slowIdealBands : List GainBand := [
  ⟨4530000, some 5000000, (15051/25000 : ℚ), (89739/100000 : ℚ)⟩,
  ⟨5000000, some 6000000, (14449/50000 : ℚ), (15067/25000 : ℚ)⟩,
  ⟨6000000, some 8000000, (22773/250000 : ℚ), (28929/100000 : ℚ)⟩,
  ⟨8000000, some 12000000, (4507/250000 : ℚ), (91187/1000000 : ℚ)⟩,
  ⟨12000000, some 20000000, (23763/10000000 : ℚ), (282/15625 : ℚ)⟩,
  ⟨20000000, some 50000000, (4019/62500000 : ℚ), (5947/2500000 : ℚ)⟩,
  ⟨50000000, some 100000000, (11161/5000000000 : ℚ), (64373/1000000000 : ℚ)⟩,
  ⟨100000000, none, 0, (22353/10000000000 : ℚ)⟩]
/-- Characteristic polynomial of `slowIdealLTI`. -/
private def slowIdealChi : List ℚ := [
    ((195405665611902586163950582173125 * 10 ^ 102) / (354724252988469 * 10 ^ 40 +
      5741316247209951077053359802152981069513) : ℚ),
    ((2141268167520944088504072456012088707625 * 10 ^ 89) / (1064172758965408 * 10 ^ 40 +
      7223948741629853231160079406458943208539) : ℚ),
    (((331230 * 10 ^ 40 + 4151560458752629176452898004127968641325) * 10 ^ 76) / (1064172758965408
      * 10 ^ 40 + 7223948741629853231160079406458943208539) : ℚ),
    (((27971560628 * 10 ^ 40 + 3489156143079457031924973410887774056822) * 10 ^ 64) /
      (1064172758965408 * 10 ^ 40 + 7223948741629853231160079406458943208539) : ℚ),
    (((133737009425081688 * 10 ^ 40 + 6902166013403283289278065955265182539336) * 10 ^ 50) /
      (1064172758965408 * 10 ^ 40 + 7223948741629853231160079406458943208539) : ℚ),
    (((594081877007762001 * 10 ^ 40 + 2160045744755314166438866907772657755906) * 10 ^ 40) /
      (50674893284067 * 10 ^ 40 + 820188035315707296721908543164711581359) : ℚ),
    (((3045453495719912132 * 10 ^ 40 + 255508188390124151665121017163181542525) * 10 ^ 28) /
      (58855857472 * 10 ^ 40 + 7840673853699553667011291415264999665019) : ℚ),
    (((516123324617173847640 * 10 ^ 40 + 4738661135323863145215651895136387663125) * 10 ^ 17) /
      (38303018355 * 10 ^ 40 + 3039168698439392069007348381362936289933) : ℚ),
    (((44228615990714773 * 10 ^ 40 + 9521987956109470123235348021722758987825) * 10 ^ 10) /
      (202661472 * 10 ^ 40 + 7793858035441478264915382795668586964497) : ℚ),
    ((200780554181313005543702424209117056417 * 10 ^ 6) / 95763546149766714724081882231151379 :
      ℚ),
    (1 : ℚ)]

/-- Transfer-function numerator of `slowIdealLTI`. -/
private def slowIdealNum : List ℚ := [
    ((535792662718979745271995023825 * 10 ^ 104) / (935947897067 * 10 ^ 40 +
      2020425636536174013395919155150799422347) : ℚ),
    ((75447765404009773732634192604159065 * 10 ^ 92) / (21717811407457 * 10 ^ 40 +
      3208652015135303127166532232784876392011) : ℚ),
    (((111 * 10 ^ 40 + 9023761574467895195669476324686686197475) * 10 ^ 76) / (21717811407457 * 10
      ^ 40 + 3208652015135303127166532232784876392011) : ℚ),
    (-((6258 * 10 ^ 40 + 4175334465826795202363625677303538800875) * 10 ^ 65) / (21717811407457 *
      10 ^ 40 + 3208652015135303127166532232784876392011) : ℚ),
    (-((22811478 * 10 ^ 40 + 3189153277535316590715122463396114359375) * 10 ^ 52) / (1974346491587
      * 10 ^ 40 + 291695637739573011560593839344079672001) : ℚ),
    (-((11978 * 10 ^ 40 + 4741023742657948227098013721840826010125) * 10 ^ 46) / (1034181495593 *
      10 ^ 40 + 2057554857863585863198406296799279828191) : ℚ),
    (((15 * 10 ^ 40 + 6276746320169970354180219612163799895275) * 10 ^ 38) / (49246737885 * 10 ^
      40 + 3907502612279218374438019347466632372771) : ℚ),
    ((3736927595282284836359638939 * 10 ^ 34) / (43 * 10 ^ 40 +
      5415106018013254806157951917778848949967) : ℚ),
    ((2555341606456811 * 10 ^ 28) / 384972330532616438935059034495659 : ℚ)]

/-- Precomputed gain numerator `sqAbsImag slowIdealNum` in `u = ω²`. -/
private def slowIdealGainNum : List ℚ := [
    (((28707377742349438780 * 10 ^ 40 + 3660129843283195115916142235562317630625) * 10 ^ 208) /
      ((875998466024517829827628 * 10 ^ 40 + 2982111799045301479901213972220167161622) * 10 ^ 40 +
      6039645675068521784965179350188882988409) : ℚ),
    (((14258488239494930890608677154005040 * 10 ^ 40 + 4135346340200626250598688353197000982625) *
      10 ^ 181) / ((23111503284164283476498636886 * 10 ^ 40 +
      7381394693782630008418074552924109463104) * 10 ^ 40 +
      1769381890976314849998844170042286581929) : ℚ),
    ((((770598 * 10 ^ 40 + 2143568712931635372270157735327114112980) * 10 ^ 40 +
      6218275012377409757325713410103434905625) * 10 ^ 152) / ((23111503284164283476498636886 * 10
      ^ 40 + 7381394693782630008418074552924109463104) * 10 ^ 40 +
      1769381890976314849998844170042286581929) : ℚ),
    ((((2040414867 * 10 ^ 40 + 9607449938955686369848447291504259576676) * 10 ^ 40 +
      3443187572222206136053203559900616328125) * 10 ^ 129) / ((471663332329883336255074222 * 10 ^
      40 + 1783293769260870000171797439855594070675) * 10 ^ 40 +
      5954477181448496221428547840204944624121) : ℚ),
    ((((119578061375868 * 10 ^ 40 + 437121049706215984402347293757848542363) * 10 ^ 40 +
      7309806621736822312028539966377685546875) * 10 ^ 104) / ((2522263809250713028102001 * 10 ^
      40 + 1881194084327598235295036349945751839950) * 10 ^ 40 +
      1368740519686890354125286352086657457883) : ℚ),
    ((((958496285 * 10 ^ 40 + 4068861778908417721016976488423712648730) * 10 ^ 40 +
      262380733987858372913660997648196953125) * 10 ^ 91) / ((1069531365827399855453683 * 10 ^ 40
      + 434882752311249138322385028208289328958) * 10 ^ 40 +
      4480622397236844662633624825034478332481) : ℚ),
    ((((1346 * 10 ^ 40 + 44852200910719590804051534140837640932) * 10 ^ 40 +
      3332530679623911004722939877797847325625) * 10 ^ 76) / ((2425241192352380624611 * 10 ^ 40 +
      5261757103746737526390753707546957572174) * 10 ^ 40 +
      5089525220855412346173772391893502218441) : ℚ),
    (((5977818412509706 * 10 ^ 40 + 8343427442091169763067448620163328363605) * 10 ^ 67) / ((1895
      * 10 ^ 40 + 8631454867772250198102552275673415413585) * 10 ^ 40 +
      8487198612248841812055160342698469301089) : ℚ),
    ((6529770725689275544965608289721 * 10 ^ 56) / (14820369527571408326994506 * 10 ^ 40 +
      1418551909650869444077238007712489844281) : ℚ)]

/-- Precomputed gain denominator `sqAbsImag slowIdealChi` in `u = ω²`. -/
private def slowIdealGainDen : List ℚ := [
    (((3818337415323068890359790 * 10 ^ 40 + 27484237949011167797406613047472265625) * 10 ^ 204) /
      ((125829295658227765594270356383 * 10 ^ 40 + 3520926666149874490276183677031262632456) * 10
      ^ 40 + 744412517537714183327040481341338057169) : ℚ),
    (((70157138057006363568852736372493078187 * 10 ^ 40 +
      6497873699414354080177665026609656796875) * 10 ^ 178) / ((1132463660924049890348433207450 *
      10 ^ 40 + 1688339995348870412485653093281363692104) * 10 ^ 40 +
      6699712657839427649943364332072042514521) : ℚ),
    ((((622682754 * 10 ^ 40 + 6563546005230189689004489699684556456803) * 10 ^ 40 +
      9861465371954302776215047986873850185625) * 10 ^ 152) / ((125829295658227765594270356383 *
      10 ^ 40 + 3520926666149874490276183677031262632456) * 10 ^ 40 +
      744412517537714183327040481341338057169) : ℚ),
    (-(((241737982543237246 * 10 ^ 40 + 9184816795713430517392744391580084140648) * 10 ^ 40 +
      5067770721100037556670799366131252440112) * 10 ^ 129) / ((53926840996383328111830152735 * 10
      ^ 40 + 7223254285492803352975507290156255413909) * 10 ^ 40 +
      7461891078944734649997303063432002024501) : ℚ),
    ((((11264950181538935040392945059309442 * 10 ^ 40 + 5452381219918594993918822044918259671888)
      * 10 ^ 40 + 9733931900984523633126607949432242380896) * 10 ^ 100) /
      ((1132463660924049890348433207450 * 10 ^ 40 + 1688339995348870412485653093281363692104) * 10
      ^ 40 + 6699712657839427649943364332072042514521) : ℚ),
    ((((36799233798218323682670889300841847 * 10 ^ 40 + 1980914344005115002331427175845802454228)
      * 10 ^ 40 + 7195541238822178625267058106265804909848) * 10 ^ 80) /
      ((2567944809351587052944292987 * 10 ^ 40 + 4153488299309181112046452728102678829233) * 10 ^
      40 + 7974375765664034983333204907782476286881) : ℚ),
    ((((324029652221354926147579274528632238853 * 10 ^ 40 +
      8805179859932291916794072550876469124607) * 10 ^ 40 +
      5523293614552400016001187101857492450625) * 10 ^ 56) / ((5823004102838065879692274 * 10 ^ 40
      + 3478806095916800864199651820245130790995) * 10 ^ 40 +
      9950055273845043163227512936298826476841) : ℚ),
    ((((3465640206780941712735788031908060832053 * 10 ^ 40 +
      2906259281974943151824175380752890311937) * 10 ^ 40 +
      923760260169359342530578659593497265625) * 10 ^ 34) / ((1467121215126748772913 * 10 ^ 40 +
      1454643186217162207322801625553097790574) * 10 ^ 40 +
      7029465874344632160031047496330637144489) : ℚ),
    ((((60540353310546798806851488460381 * 10 ^ 40 + 2683497836196355894911595674966891790045) *
      10 ^ 40 + 6714033877242872355648403590635974480625) * 10 ^ 20) / ((41071672549109733 * 10 ^
      40 + 117618617709084772604555382033693152425) * 10 ^ 40 +
      4801014234368420386667787325312738463009) : ℚ),
    (((2564557491815309420243468278285907658 * 10 ^ 40 + 158502122799241844219991798686876315005)
      * 10 ^ 11) / (8253591094060649434734348701577 * 10 ^ 40 +
      782640091510027837684078753644122414769) : ℚ),
    (1 : ℚ)]

private theorem slowIdeal_resolvent_coeffs :
    slowIdealLTI.resolventOk = true ∧ slowIdealLTI.charCoeffs = slowIdealChi ∧
      slowIdealLTI.numCoeffs 0 0 = slowIdealNum := by
  decide +kernel

private theorem slowIdeal_dc_check :
    slowIdealLTI.dcCheck = true ∧ slowIdealLTI.dcGain =
    [[2544480152500503700626030092/24485007829825682344922933]] := by
  refine ⟨dcCheck_of_resolventOk slowIdeal_resolvent_coeffs.1 slowIdeal_resolvent_coeffs.2.1
    (by decide +kernel), ?_⟩
  rw [dcGain_of_num_chi (by omega) rfl slowIdeal_resolvent_coeffs.2.2
    slowIdeal_resolvent_coeffs.2.1]
  decide +kernel

private theorem slowIdeal_gainNum_eq : slowIdealLTI.gainNum 0 0 = slowIdealGainNum := by
  rw [RatLTI.gainNum, slowIdeal_resolvent_coeffs.2.2]
  decide +kernel

private theorem slowIdeal_gainDen_eq : slowIdealLTI.gainDen = slowIdealGainDen := by
  rw [RatLTI.gainDen, slowIdeal_resolvent_coeffs.2.1]
  decide +kernel

private theorem slowIdeal_rootFree_zero : rootFreeOn slowIdealGainDen 0 none = true := by
  decide +kernel

private theorem slowIdealBands_edges : slowIdealBands.all bandEdgesOk = true := by
  decide +kernel

private theorem slowIdeal_bands_nonneg_1 :
    (slowIdealBands.take 2).all
      (bandNonnegOk slowIdealGainNum slowIdealGainDen) = true := by
  decide +kernel

private theorem slowIdeal_bands_nonneg_2 :
    ((slowIdealBands.drop 2).take 2).all
      (bandNonnegOk slowIdealGainNum slowIdealGainDen) = true := by
  decide +kernel

private theorem slowIdeal_bands_nonneg_3 :
    ((slowIdealBands.drop 4).take 2).all
      (bandNonnegOk slowIdealGainNum slowIdealGainDen) = true := by
  decide +kernel

private theorem slowIdeal_bands_nonneg_4 :
    (slowIdealBands.drop 6).all
      (bandNonnegOk slowIdealGainNum slowIdealGainDen) = true := by
  decide +kernel

private theorem slowIdeal_bands_nonneg :
    slowIdealBands.all (bandNonnegOk slowIdealGainNum slowIdealGainDen) = true := by
  refine list_all_of_take_drop 2 slowIdeal_bands_nonneg_1 ?_
  refine list_all_of_take_drop 2 slowIdeal_bands_nonneg_2 ?_
  rw [List.drop_drop]
  refine list_all_of_take_drop 2 slowIdeal_bands_nonneg_3 ?_
  rw [List.drop_drop]
  exact slowIdeal_bands_nonneg_4

/-- The kernel checks on `slowIdealLTI` in one evaluation: the DC gain and the gain checks of the
stop-band bands `slowIdealBands`. -/
theorem slowIdeal_checks :
    (slowIdealLTI.dcCheck = true ∧ slowIdealLTI.dcGain =
    [[2544480152500503700626030092/24485007829825682344922933]]) ∧
      slowIdealBands.all (·.check slowIdealLTI 0) = true :=
  ⟨slowIdeal_dc_check,
    List.all_eq_true.2 fun b hb =>
      check_of_bandNonnegOk (G := slowIdealLTI) (j := 0) (N := slowIdealGainNum)
        (Q := slowIdealGainDen) slowIdeal_resolvent_coeffs.1 slowIdeal_gainNum_eq
        slowIdeal_gainDen_eq slowIdeal_rootFree_zero
        (List.all_eq_true.1 slowIdealBands_edges b hb)
        (List.all_eq_true.1 slowIdeal_bands_nonneg b hb)⟩

/-- The DC gain of the corner `slowIdealText`:
`H 0 = 2544480152500503700626030092/24485007829825682344922933 ≈ 103.92` (`40.3340 dB`), exactly. -/
theorem slowIdealGain_zero : slowIdealGain 0 =
    ((2544480152500503700626030092/24485007829825682344922933 : ℚ) : ℝ) :=
  (slowIdealGain_eq 0).trans
    (norm_hzGain_zero slowIdeal_checks.1.1 slowIdeal_checks.1.2 (by norm_num))

/-- The bands of `slowIdealBands` cover the stop band `[4.53 MHz, ∞)`, and their upper bounds
against the levels. -/
theorem slowIdeal_levels :
    coversFrom 4530000 slowIdealBands = true ∧
      slowIdealBands.all (fun b => dbLe (b.hi ^ 2 /
    (2544480152500503700626030092/24485007829825682344922933) ^ 2) (-(4127/100))) = true ∧
      slowIdealBands.all (fun b => dbLe (b.hi ^ 2 / 1 ^ 2) (-(47/50))) = true ∧
      slowIdealBands.all (fun b => decide (b.hi ≤
    (2544480152500503700626030092/24485007829825682344922933) / 100)) = true ∧
      slowIdealBands.all (fun b => decide (b.hi ≤ 1)) = true := by
  decide +kernel

/-- **Both stop-band readings hold at this corner** (slow BOM corner, ideal source at J4): from
`4.53 MHz` on, the gain is at least `40 dB` below the DC gain and at most unity (`0 dB`) at the
op-amp output. -/
public theorem slowIdeal_stopband {f : ℝ} (h : 4530000 ≤ f) :
    slowIdealGain f ≤ slowIdealGain 0 / 100 ∧ slowIdealGain f ≤ 1 := by
  have hf := exists_mem_of_coversFrom slowIdeal_levels.1 (by simpa using h)
  have hT : ∀ b ∈ slowIdealBands, b.check slowIdealLTI 0 = true := List.all_eq_true.1
    slowIdeal_checks.2
  rw [slowIdealGain_zero, slowIdealGain_eq]
  refine ⟨?_, ?_⟩
  · simpa using norm_le_of_cover hT (List.all_eq_true.1 slowIdeal_levels.2.2.2.1) hf
  · simpa using norm_le_of_cover hT (List.all_eq_true.1 slowIdeal_levels.2.2.2.2) hf

/-- **The margins at this corner** (slow BOM corner, ideal source at J4): from `4.53 MHz` on, the
gain is at least `41.27 dB` below the DC gain and at least `0.94 dB` below unity. -/
theorem slowIdeal_stopband_db {f : ℝ} (h : 4530000 ≤ f) :
    slowIdealGain f ≤ (10 : ℝ) ^ (((-(4127/100) : ℚ) : ℝ) / 20) * slowIdealGain 0 ∧
      slowIdealGain f ≤ (10 : ℝ) ^ (((-(47/50) : ℚ) : ℝ) / 20) := by
  have hf := exists_mem_of_coversFrom slowIdeal_levels.1 (by simpa using h)
  have hT : ∀ b ∈ slowIdealBands, b.check slowIdealLTI 0 = true := List.all_eq_true.1
    slowIdeal_checks.2
  rw [slowIdealGain_zero, slowIdealGain_eq]
  refine ⟨?_, ?_⟩
  · exact norm_le_db_of_cover hT (List.all_eq_true.1 slowIdeal_levels.2.1) (by norm_num) hf
  · simpa using norm_le_db_of_cover (g₀ := 1) hT (List.all_eq_true.1 slowIdeal_levels.2.2.1)
      (by norm_num) hf

end CslibFrontierTests.TIDA060021Tolerance
