/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

public import CslibFrontierTests.TIDA060021ToleranceSlowOpIdeal

/-! # TIDA-060021 slow joint corner (ideal source at J4): resolvent and frequency checks

Factored resolvent check, algebraic DC gain, and stop-band gain-band checks
for `slowOpIdealLTI`.
-/

namespace CslibFrontierTests.TIDA060021Tolerance

open Set Matrix Real Cslib.LinearAlgebra Cslib.RealRoot Cslib.Electrical Cslib.Electrical.Text
open CslibFrontierTests.TIDA060021 CslibFrontierTests.TIDA060021Board

/-- The stop-band gain bands of `slowOpIdealLTI`. -/
def slowOpIdealBands : List GainBand := [
  ⟨4530000, some 5000000, (10497/20000 : ℚ), (19553/25000 : ℚ)⟩,
  ⟨5000000, some 6000000, (12599/50000 : ℚ), (52541/100000 : ℚ)⟩,
  ⟨6000000, some 8000000, (9923/125000 : ℚ), (12613/50000 : ℚ)⟩,
  ⟨8000000, some 12000000, (7827/500000 : ℚ), (79467/1000000 : ℚ)⟩,
  ⟨12000000, some 20000000, (20351/10000000 : ℚ), (15671/1000000 : ℚ)⟩,
  ⟨20000000, some 50000000, (49313/1000000000 : ℚ), (20373/10000000 : ℚ)⟩,
  ⟨50000000, some 100000000, (33/19531250 : ℚ), (6171/125000000 : ℚ)⟩,
  ⟨100000000, none, 0, (8459/5000000000 : ℚ)⟩]
/-- Characteristic polynomial of `slowOpIdealLTI`. -/
private def slowOpIdealChi : List ℚ := [
    ((4885141640297564654098764554328125 * 10 ^ 102) / (9624809253341185 * 10 ^ 40 +
      6981078241572566526214363390963521329417) : ℚ),
    ((7977720926856794421907024892938430696875 * 10 ^ 89) / (4124918251431936 * 10 ^ 40 +
      7277604960673957082663298596127223426893) : ℚ),
    (((8917596 * 10 ^ 40 + 5045275220402002239566408488102035158125) * 10 ^ 76) /
      (28874427760023557 * 10 ^ 40 + 943234724717699578643090172890563988251) : ℚ),
    (((11143002982 * 10 ^ 40 + 2082318248110512596161421766102534959365) * 10 ^ 65) /
      (4124918251431936 * 10 ^ 40 + 7277604960673957082663298596127223426893) : ℚ),
    (((936935652669317 * 10 ^ 40 + 4473933159238107594059044245746604860849) * 10 ^ 52) /
      (704254335610330 * 10 ^ 40 + 6608371578651651209235197321290013755811) : ℚ),
    (((17939317626267360461 * 10 ^ 40 + 337150686861424783611361170344432692718) * 10 ^ 40) /
      (1374972750477312 * 10 ^ 40 + 2425868320224652360887766198709074475631) : ℚ),
    (((3930114295667473514793 * 10 ^ 40 + 8156127233592313068540964754397977715584) * 10 ^ 28) /
      (65474892879872 * 10 ^ 40 + 115517539058316779089893628509955927411) : ℚ),
    (((164986347146233766349 * 10 ^ 40 + 7512885056861268044563502928623691217876) * 10 ^ 19) /
      (1039284013966 * 10 ^ 40 + 2224055833953306615541109422674761205197) : ℚ),
    (((13542375074408096 * 10 ^ 40 + 1370930956814535034008147098824184185424) * 10 ^ 10) /
      (53386963 * 10 ^ 40 + 2694417427227305352987904716156710061191) : ℚ),
    ((116489 * 10 ^ 40 + 4607273747430827161047000712734489200000) /
      498828023974157961771710102965251213 : ℚ),
    (1 : ℚ)]

/-- Transfer-function numerator of `slowOpIdealLTI`. -/
private def slowOpIdealNum : List ℚ := [
    ((13394816567974493631799875595625 * 10 ^ 104) / (25395275074778 * 10 ^ 40 +
      8540847172141352418274971935068505333323) : ℚ),
    ((110942347646970327056242681940819875 * 10 ^ 92) / (34663178583461 * 10 ^ 40 +
      6531744579501461824224061332740564902747) : ℚ),
    (((252 * 10 ^ 40 + 8417598199675311955690376077261882380625) * 10 ^ 76) / (53570366901713 * 10
      ^ 40 + 4639968895593168273800822059689963940609) : ℚ),
    (-((1933 * 10 ^ 40 + 630818335910879051102929478261228176245) * 10 ^ 67) / (589274035918848 *
      10 ^ 40 + 1039657851524851011809042656589603346699) : ℚ),
    (-((733232 * 10 ^ 40 + 3197124405148122939422998769710023787901) * 10 ^ 56) / (589274035918848
      * 10 ^ 40 + 1039657851524851011809042656589603346699) : ℚ),
    (-((30863 * 10 ^ 40 + 7846948771755481205715802409979753538992) * 10 ^ 47) / (28060668377088 *
      10 ^ 40 + 49507516739278619609954412218552540319) : ℚ),
    (((583 * 10 ^ 40 + 9616503099440799922250265718602291220384) * 10 ^ 38) / (1336222303670 * 10
      ^ 40 + 8573786072225679934267140686296121549539) : ℚ),
    ((230580748697861284878406729264 * 10 ^ 33) / (226 * 10 ^ 40 +
      8057791049054118318643659989624153485649) : ℚ),
    ((2555341606456811 * 10 ^ 28) / 384972330532616438935059034495659 : ℚ)]

/-- Precomputed gain numerator `sqAbsImag slowOpIdealNum` in `u = ω²`. -/
private def slowOpIdealGainNum : List ℚ := [
    (((17942111088968399237728 * 10 ^ 40 + 7581152051996947447588897226448519140625) * 10 ^ 208) /
      ((644919996123684132924410918 * 10 ^ 40 + 6201351829765577864154107598498340997052) * 10 ^
      40 + 1077839209522363155983560703695334222329) : ℚ),
    (((8957984434090854099175751636213813608 * 10 ^ 40 + 3657808598429962128565720420968582890625)
      * 10 ^ 181) / ((17014950580996306384419546507217 * 10 ^ 40 +
      110277841149589074316857206159028939925) * 10 ^ 40 +
      553409286038669341056884806398515633449) : ℚ),
    ((((512981539 * 10 ^ 40 + 7272580791910214002831686119401749498271) * 10 ^ 40 +
      2775398975511548529535605876381191015625) * 10 ^ 152) / ((17014950580996306384419546507217 *
      10 ^ 40 + 110277841149589074316857206159028939925) * 10 ^ 40 +
      553409286038669341056884806398515633449) : ℚ),
    ((((184739760 * 10 ^ 40 + 3922881038391532379250292936081327072107) * 10 ^ 40 +
      9208508417400921846912542653130517000125) * 10 ^ 133) / ((347243889408087885396317275657 *
      10 ^ 40 + 4900209751860195695394221575635898549794) * 10 ^ 40 +
      3888845087470176925327691526661194196601) : ℚ),
    ((((228639206152 * 10 ^ 40 + 2605813095252610715717069221235570115815) * 10 ^ 40 +
      9737924010494495564922848804680056817801) * 10 ^ 112) / ((347243889408087885396317275657 *
      10 ^ 40 + 4900209751860195695394221575635898549794) * 10 ^ 40 +
      3888845087470176925327691526661194196601) : ℚ),
    ((((790367092 * 10 ^ 40 + 4036478650166261043812669473796422413892) * 10 ^ 40 +
      9624679849593477789881854679098831924032) * 10 ^ 94) / ((787401109768906769606161622 * 10 ^
      40 + 8060998208054104752143751069332507706462) * 10 ^ 40 +
      1187956564824195412529087735888120621761) : ℚ),
    ((((1384703 * 10 ^ 40 + 7560142158414427756659975795823079690172) * 10 ^ 40 +
      8881900735135168663013523038753885267456) * 10 ^ 76) / ((1785490044827452992304221 * 10 ^ 40
      + 3669072558294907267011663834624336752168) * 10 ^ 40 +
      8483419402641324706150859609378431112521) : ℚ),
    (((2332305163782259845 * 10 ^ 40 + 473385655216805654318099604775436310848) * 10 ^ 66) /
      ((51440 * 10 ^ 40 + 8614353831483146887745370846357244551162) * 10 ^ 40 +
      8335771479287409567861569369796448951201) : ℚ),
    ((6529770725689275544965608289721 * 10 ^ 56) / (14820369527571408326994506 * 10 ^ 40 +
      1418551909650869444077238007712489844281) : ℚ)]

/-- Precomputed gain denominator `sqAbsImag slowOpIdealChi` in `u = ω²`. -/
private def slowOpIdealGainDen : List ℚ := [
    (((2386460884576918056474868751 * 10 ^ 40 + 7177648718131979873379133154670166015625) * 10 ^
      204) / ((92636953163202112537395308761514 * 10 ^ 40 +
      8378179357369984960169555900199157561814) * 10 ^ 40 +
      1901895001766088634643039501503029559889) : ℚ),
    ((((5 * 10 ^ 40 + 473420721526824384317266053558432982963) * 10 ^ 40 +
      9445535088504351747007735935283544921875) * 10 ^ 178) / ((833732578468819012836557778853633
      * 10 ^ 40 + 5403614216329864641526003101792418056327) * 10 ^ 40 +
      7117055015894797711787355513527266039001) : ℚ),
    ((((135750021960 * 10 ^ 40 + 9363706707198063097807252331908396600077) * 10 ^ 40 +
      834083580663905745194511317283241796875) * 10 ^ 152) / ((30878984387734037512465102920504 *
      10 ^ 40 + 9459393119123328320056518633399719187271) * 10 ^ 40 +
      3967298333922029544881013167167676519963) : ℚ),
    (-(((1171462292314476140454 * 10 ^ 40 + 5004746371143825252995845204204867745099) * 10 ^ 40 +
      3060086080682075112663083959110134005625) * 10 ^ 129) / ((277910859489606337612185926284544
      * 10 ^ 40 + 5134538072109954880508667700597472685442) * 10 ^ 40 +
      5705685005298265903929118504509088679667) : ℚ),
    ((((918365248397169965209190235460345 * 10 ^ 40 + 960716597386456605300735466163383564680) *
      10 ^ 40 + 797203488789226500410313327190563420681) * 10 ^ 104) /
      ((833732578468819012836557778853633 * 10 ^ 40 + 5403614216329864641526003101792418056327) *
      10 ^ 40 + 7117055015894797711787355513527266039001) : ℚ),
    ((((35794009965542823710089688500697173977 * 10 ^ 40 +
      8091241466195554653154454379572407448492) * 10 ^ 40 +
      3476877775276839837692101651613357820612) * 10 ^ 80) / ((1890550064555145153824394056357 *
      10 ^ 40 + 4456697537905509897146317467351003215547) * 10 ^ 40 +
      2283712142893185482339653867377612848161) : ℚ),
    (((((1 * 10 ^ 40 + 2853491743190500343140479417716578810065) * 10 ^ 40 +
      8251475603989374517173411964833766857402) * 10 ^ 40 +
      9723549071657259061567221688335034796416) * 10 ^ 56) / ((104560038966602795963961841 * 10 ^
      40 + 5108371035757862148658655291049574194083) * 10 ^ 40 +
      455853310776112669956437124819831735681) : ℚ),
    ((((623057096368734070168593486574016342901 * 10 ^ 40 +
      3296045367413125347039962079243871268196) * 10 ^ 40 +
      1532070484117700973027295839444165324688) * 10 ^ 38) / ((1080111261685743168184035 * 10 ^ 40
      + 1478821671067289581278660838229537047608) * 10 ^ 40 +
      3156636428758332229646816306907939808809) : ℚ),
    ((((1130574587216145031827560989419061 * 10 ^ 40 + 9673200879561541277514943759531608766480) *
      10 ^ 40 + 3891807747776795230737094232513291294976) * 10 ^ 20) / ((512498825258153309 * 10 ^
      40 + 7057919914564651504569823513899784644334) * 10 ^ 40 +
      9554187683661573407814626275867875710931) : ℚ),
    (((8513636723305645119530769423366371788966 * 10 ^ 40 +
      7444625760869112202709463278755485757488) * 10 ^ 10) / (223946457751766799242610471419200 *
      10 ^ 40 + 2026363507688327168135102756205781742321) : ℚ),
    (1 : ℚ)]

private theorem slowOpIdeal_resolvent_coeffs :
    slowOpIdealLTI.resolventOk = true ∧ slowOpIdealLTI.charCoeffs = slowOpIdealChi ∧
      slowOpIdealLTI.numCoeffs 0 0 = slowOpIdealNum := by
  decide +kernel

private theorem slowOpIdeal_dc_check :
    slowOpIdealLTI.dcCheck = true ∧ slowOpIdealLTI.dcGain =
    [[2544480152500503700626030092/24485007829825682344922933]] := by
  refine ⟨dcCheck_of_resolventOk slowOpIdeal_resolvent_coeffs.1 slowOpIdeal_resolvent_coeffs.2.1
    (by decide +kernel), ?_⟩
  rw [dcGain_of_num_chi (by omega) rfl slowOpIdeal_resolvent_coeffs.2.2
    slowOpIdeal_resolvent_coeffs.2.1]
  decide +kernel

private theorem slowOpIdeal_gainNum_eq : slowOpIdealLTI.gainNum 0 0 = slowOpIdealGainNum := by
  rw [RatLTI.gainNum, slowOpIdeal_resolvent_coeffs.2.2]
  decide +kernel

private theorem slowOpIdeal_gainDen_eq : slowOpIdealLTI.gainDen = slowOpIdealGainDen := by
  rw [RatLTI.gainDen, slowOpIdeal_resolvent_coeffs.2.1]
  decide +kernel

private theorem slowOpIdeal_rootFree_zero : rootFreeOn slowOpIdealGainDen 0 none = true := by
  decide +kernel

private theorem slowOpIdealBands_edges : slowOpIdealBands.all bandEdgesOk = true := by
  decide +kernel

private theorem slowOpIdeal_bands_nonneg_1 :
    (slowOpIdealBands.take 2).all
      (bandNonnegOk slowOpIdealGainNum slowOpIdealGainDen) = true := by
  decide +kernel

private theorem slowOpIdeal_bands_nonneg_2 :
    ((slowOpIdealBands.drop 2).take 2).all
      (bandNonnegOk slowOpIdealGainNum slowOpIdealGainDen) = true := by
  decide +kernel

private theorem slowOpIdeal_bands_nonneg_3 :
    ((slowOpIdealBands.drop 4).take 2).all
      (bandNonnegOk slowOpIdealGainNum slowOpIdealGainDen) = true := by
  decide +kernel

private theorem slowOpIdeal_bands_nonneg_4 :
    (slowOpIdealBands.drop 6).all
      (bandNonnegOk slowOpIdealGainNum slowOpIdealGainDen) = true := by
  decide +kernel

private theorem slowOpIdeal_bands_nonneg :
    slowOpIdealBands.all (bandNonnegOk slowOpIdealGainNum slowOpIdealGainDen) = true := by
  refine list_all_of_take_drop 2 slowOpIdeal_bands_nonneg_1 ?_
  refine list_all_of_take_drop 2 slowOpIdeal_bands_nonneg_2 ?_
  rw [List.drop_drop]
  refine list_all_of_take_drop 2 slowOpIdeal_bands_nonneg_3 ?_
  rw [List.drop_drop]
  exact slowOpIdeal_bands_nonneg_4

/-- The kernel checks on `slowOpIdealLTI` in one evaluation: the DC gain and the gain checks of the
stop-band bands `slowOpIdealBands`. -/
theorem slowOpIdeal_checks :
    (slowOpIdealLTI.dcCheck = true ∧ slowOpIdealLTI.dcGain =
    [[2544480152500503700626030092/24485007829825682344922933]]) ∧
      slowOpIdealBands.all (·.check slowOpIdealLTI 0) = true :=
  ⟨slowOpIdeal_dc_check,
    List.all_eq_true.2 fun b hb =>
      check_of_bandNonnegOk (G := slowOpIdealLTI) (j := 0) (N := slowOpIdealGainNum)
        (Q := slowOpIdealGainDen) slowOpIdeal_resolvent_coeffs.1 slowOpIdeal_gainNum_eq
        slowOpIdeal_gainDen_eq slowOpIdeal_rootFree_zero
        (List.all_eq_true.1 slowOpIdealBands_edges b hb)
        (List.all_eq_true.1 slowOpIdeal_bands_nonneg b hb)⟩

/-- The DC gain of the corner `slowOpIdealText`:
`H 0 = 2544480152500503700626030092/24485007829825682344922933 ≈ 103.92` (`40.3340 dB`), exactly. -/
theorem slowOpIdealGain_zero : slowOpIdealGain 0 =
    ((2544480152500503700626030092/24485007829825682344922933 : ℚ) : ℝ) :=
  (slowOpIdealGain_eq 0).trans
    (norm_hzGain_zero slowOpIdeal_checks.1.1 slowOpIdeal_checks.1.2 (by norm_num))

/-- The bands of `slowOpIdealBands` cover the stop band `[4.53 MHz, ∞)`, and their upper bounds
against the levels. -/
theorem slowOpIdeal_levels :
    coversFrom 4530000 slowOpIdealBands = true ∧
      slowOpIdealBands.all (fun b => dbLe (b.hi ^ 2 /
    (2544480152500503700626030092/24485007829825682344922933) ^ 2) (-(2123/50))) = true ∧
      slowOpIdealBands.all (fun b => dbLe (b.hi ^ 2 / 1 ^ 2) (-(213/100))) = true ∧
      slowOpIdealBands.all (fun b => decide (b.hi ≤
    (2544480152500503700626030092/24485007829825682344922933) / 100)) = true ∧
      slowOpIdealBands.all (fun b => decide (b.hi ≤ 1)) = true := by
  decide +kernel

/-- **Both stop-band readings hold at this corner** (slow joint corner, ideal source at J4): from
`4.53 MHz` on, the gain is at least `40 dB` below the DC gain and at most unity (`0 dB`) at the
op-amp output. -/
public theorem slowOpIdeal_stopband {f : ℝ} (h : 4530000 ≤ f) :
    slowOpIdealGain f ≤ slowOpIdealGain 0 / 100 ∧ slowOpIdealGain f ≤ 1 := by
  have hf := exists_mem_of_coversFrom slowOpIdeal_levels.1 (by simpa using h)
  have hT : ∀ b ∈ slowOpIdealBands, b.check slowOpIdealLTI 0 = true := List.all_eq_true.1
    slowOpIdeal_checks.2
  rw [slowOpIdealGain_zero, slowOpIdealGain_eq]
  refine ⟨?_, ?_⟩
  · simpa using norm_le_of_cover hT (List.all_eq_true.1 slowOpIdeal_levels.2.2.2.1) hf
  · simpa using norm_le_of_cover hT (List.all_eq_true.1 slowOpIdeal_levels.2.2.2.2) hf

/-- **The margins at this corner** (slow joint corner, ideal source at J4): from `4.53 MHz` on, the
gain is at least `42.46 dB` below the DC gain and at least `2.13 dB` below unity. -/
theorem slowOpIdeal_stopband_db {f : ℝ} (h : 4530000 ≤ f) :
    slowOpIdealGain f ≤ (10 : ℝ) ^ (((-(2123/50) : ℚ) : ℝ) / 20) * slowOpIdealGain 0 ∧
      slowOpIdealGain f ≤ (10 : ℝ) ^ (((-(213/100) : ℚ) : ℝ) / 20) := by
  have hf := exists_mem_of_coversFrom slowOpIdeal_levels.1 (by simpa using h)
  have hT : ∀ b ∈ slowOpIdealBands, b.check slowOpIdealLTI 0 = true := List.all_eq_true.1
    slowOpIdeal_checks.2
  rw [slowOpIdealGain_zero, slowOpIdealGain_eq]
  refine ⟨?_, ?_⟩
  · exact norm_le_db_of_cover hT (List.all_eq_true.1 slowOpIdeal_levels.2.1) (by norm_num) hf
  · simpa using norm_le_db_of_cover (g₀ := 1) hT (List.all_eq_true.1 slowOpIdeal_levels.2.2.1)
      (by norm_num) hf

end CslibFrontierTests.TIDA060021Tolerance
