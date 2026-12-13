/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

public import CslibFrontierTests.TIDA060021ToleranceSlowOpBoard

/-! # TIDA-060021 slow joint corner (`50 Ω` generator): resolvent and frequency checks

Factored resolvent check, algebraic DC gain, and stop-band gain-band checks
for `slowOpBoardLTI`.
-/

namespace CslibFrontierTests.TIDA060021Tolerance

open Set Matrix Real Cslib.LinearAlgebra Cslib.RealRoot Cslib.Electrical Cslib.Electrical.Text
open CslibFrontierTests.TIDA060021 CslibFrontierTests.TIDA060021Board

/-- The stop-band gain bands of `slowOpBoardLTI`. -/
def slowOpBoardBands : List GainBand := [
  ⟨4530000, some 5000000, (11821/25000 : ℚ), (70621/100000 : ℚ)⟩,
  ⟨5000000, some 6000000, (22627/100000 : ℚ), (23667/50000 : ℚ)⟩,
  ⟨6000000, some 8000000, (222/3125 : ℚ), (22651/100000 : ℚ)⟩,
  ⟨8000000, some 12000000, (13973/1000000 : ℚ), (14223/200000 : ℚ)⟩,
  ⟨12000000, some 20000000, (9071/5000000 : ℚ), (13989/1000000 : ℚ)⟩,
  ⟨20000000, some 50000000, (21967/500000000 : ℚ), (9081/5000000 : ℚ)⟩,
  ⟨50000000, some 100000000, (15051/10000000000 : ℚ), (21991/500000000 : ℚ)⟩,
  ⟨100000000, none, 0, (15071/10000000000 : ℚ)⟩]
/-- Characteristic polynomial of `slowOpBoardLTI`. -/
private def slowOpBoardChi : List ℚ := [
    ((213661356245599386566189720359375 * 10 ^ 102) / (420961060063489 * 10 ^ 40 +
      807695168675588958653140219760431558013) : ℚ),
    ((8485810506545678952603827882489719759375 * 10 ^ 89) / (4630571660698379 * 10 ^ 40 +
      8884646855431478545184542417364747138143) : ℚ),
    (((51706 * 10 ^ 40 + 701778128239181761924434297733447418125) * 10 ^ 76) / (173336907084966 *
      10 ^ 40 + 920815657689948394739528325783707112123) : ℚ),
    (((1333280296 * 10 ^ 40 + 8284511084414815145101379342408576995485) * 10 ^ 65) /
      (514507962299819 * 10 ^ 40 + 9876071872825719838353838046373860793127) : ℚ),
    (((14249382512835177 * 10 ^ 40 + 9099718277087083841305856440219031805353) * 10 ^ 52) /
      (10804667208296219 * 10 ^ 40 + 7397509329340116605430598973851076655667) : ℚ),
    (((742742615551474763 * 10 ^ 40 + 3761576031423007289405887601624860205934) * 10 ^ 40) /
      (57167551366646 * 10 ^ 40 + 6652896874758413315372648671819317865903) : ℚ),
    (((1467038169413334565223 * 10 ^ 40 + 4497394146853981584316731039167778518528) * 10 ^ 28) /
      (24500379157134 * 10 ^ 40 + 2851241517753605706588278002208279085387) : ℚ),
    (((6849460749920300266 * 10 ^ 40 + 5313595615613777864260453759580615781588) * 10 ^ 19) /
      (43210545250 * 10 ^ 40 + 6777515417138895248159767686070914072461) : ℚ),
    (((142227414314392810 * 10 ^ 40 + 9342877804734876334764250769185432847152) * 10 ^ 10) /
      (561175912 * 10 ^ 40 + 3464643057365440198028048930987933948993) : ℚ),
    ((38822785 * 10 ^ 40 + 2025101312443790814508957898204792400000) /
      166313137585403481215556278115822251511 : ℚ),
    (1 : ℚ)]

/-- Transfer-function numerator of `slowOpBoardLTI`. -/
private def slowOpBoardNum : List ℚ := [
    ((13394816567974493631799875595625 * 10 ^ 104) / (28508356750121 * 10 ^ 40 +
      9518199233058944898695067543466625532073) : ℚ),
    ((110942347646970327056242681940819875 * 10 ^ 92) / (38912366896625 * 10 ^ 40 +
      410795351726314945757853297624913841497) : ℚ),
    (((252 * 10 ^ 40 + 8417598199675311955690376077261882380625) * 10 ^ 76) / (60137294294784 * 10
      ^ 40 + 1543956452667941279807591459965775936859) : ℚ),
    (-((1933 * 10 ^ 40 + 630818335910879051102929478261228176245) * 10 ^ 67) / (661510237242625 *
      10 ^ 40 + 6983520979347354077883506059623535305449) : ℚ),
    (-((733232 * 10 ^ 40 + 3197124405148122939422998769710023787901) * 10 ^ 56) / (661510237242625
      * 10 ^ 40 + 6983520979347354077883506059623535305449) : ℚ),
    (-((30863 * 10 ^ 40 + 7846948771755481205715802409979753538992) * 10 ^ 47) / (31500487487744 *
      10 ^ 40 + 808739094254635908470643145696358824069) : ℚ),
    (((583 * 10 ^ 40 + 9616503099440799922250265718602291220384) * 10 ^ 38) / (1500023213702 * 10
      ^ 40 + 990892337821649328974792530747445658289) : ℚ),
    ((230580748697861284878406729264 * 10 ^ 33) / (254 * 10 ^ 40 +
      6087823294941893928951061675122848381899) : ℚ),
    ((2555341606456811 * 10 ^ 28) / 432164192174841657005944961054409 : ℚ)]

/-- Precomputed gain numerator `sqAbsImag slowOpBoardNum` in `u = ω²`. -/
private def slowOpBoardGainNum : List ℚ := [
    (((17942111088968399237728 * 10 ^ 40 + 7581152051996947447588897226448519140625) * 10 ^ 208) /
      ((812726404592223854477385596 * 10 ^ 40 + 4053727247475043156401197878955127299299) * 10 ^
      40 + 9511506783206800483835000460410351677329) : ℚ),
    (((8957984434090854099175751636213813608 * 10 ^ 40 + 3657808598429962128565720420968582890625)
      * 10 ^ 181) / ((21442193904862951839364802042436 * 10 ^ 40 +
      2712652878858495053473077121244154871398) * 10 ^ 40 +
      9614543254535809936524698045508725488449) : ℚ),
    ((((512981539 * 10 ^ 40 + 7272580791910214002831686119401749498271) * 10 ^ 40 +
      2775398975511548529535605876381191015625) * 10 ^ 152) / ((21442193904862951839364802042436 *
      10 ^ 40 + 2712652878858495053473077121244154871398) * 10 ^ 40 +
      9614543254535809936524698045508725488449) : ℚ),
    ((((184739760 * 10 ^ 40 + 3922881038391532379250292936081327072107) * 10 ^ 40 +
      9208508417400921846912542653130517000125) * 10 ^ 133) / ((437595793976794935497240858008 *
      10 ^ 40 + 9034952099568540715377001573902941936150) * 10 ^ 40 +
      9992133535806853264010708123377729091601) : ℚ),
    ((((228639206152 * 10 ^ 40 + 2605813095252610715717069221235570115815) * 10 ^ 40 +
      9737924010494495564922848804680056817801) * 10 ^ 112) / ((437595793976794935497240858008 *
      10 ^ 40 + 9034952099568540715377001573902941936150) * 10 ^ 40 +
      9992133535806853264010708123377729091601) : ℚ),
    ((((790367092 * 10 ^ 40 + 4036478650166261043812669473796422413892) * 10 ^ 40 +
      9624679849593477789881854679098831924032) * 10 ^ 94) / ((992280711965521395685353419 * 10 ^
      40 + 5213231183899248391644845808557603042939) * 10 ^ 40 +
      1179120484208178805587325868760493716761) : ℚ),
    ((((1384703 * 10 ^ 40 + 7560142158414427756659975795823079690172) * 10 ^ 40 +
      8881900735135168663013523038753885267456) * 10 ^ 76) / ((2250069641645173232846606 * 10 ^ 40
      + 3934723880235599202702142507502398192841) * 10 ^ 40 +
      1317866486358748704774574435076554407521) : ℚ),
    (((2332305163782259845 * 10 ^ 40 + 473385655216805654318099604775436310848) * 10 ^ 66) /
      ((64825 * 10 ^ 40 + 6320393077525833711057138230115172104763) * 10 ^ 40 +
      7837710450064819278896966585202550846201) : ℚ),
    ((6529770725689275544965608289721 * 10 ^ 56) / (18676588899813347088640029 * 10 ^ 40 +
      1605684769728198015993364439769058339281) : ℚ)]

/-- Precomputed gain denominator `sqAbsImag slowOpBoardChi` in `u = ω²`. -/
private def slowOpBoardGainDen : List ℚ := [
    (((4565117515270893199331961 * 10 ^ 40 + 7492178431305119198128127261379150390625) * 10 ^ 204)
      / ((177208214089776461482353735887 * 10 ^ 40 + 9030683081643458636805562620836728552656) *
      10 ^ 40 + 1897640853343271156500204116078584508169) : ℚ),
    (((4956504490657544316360635949835134387260 * 10 ^ 40 +
      2665783181037260182372814517739306640625) * 10 ^ 178) / ((150095357334040662875553614297053
      * 10 ^ 40 + 8988570152009465374311539848709084099792) * 10 ^ 40 +
      7301802781750669555672886318561078419143) : ℚ),
    ((((7766864024164 * 10 ^ 40 + 7075847354869900024053745338293743260359) * 10 ^ 40 +
      9410749073446050628080885514868231640625) * 10 ^ 152) / ((1050667501338284640128875300079377
      * 10 ^ 40 + 2919991064066257620180778940963588698549) * 10 ^ 40 +
      1112619472254686889710204229927548934001) : ℚ),
    (-(((2391000931296153920746 * 10 ^ 40 + 591513879574344854894188769316444288205) * 10 ^ 40 +
      2891311861986435107453393112271372130625) * 10 ^ 129) / ((350222500446094880042958433359792
      * 10 ^ 40 + 4306663688022085873393592980321196232849) * 10 ^ 40 +
      7037539824084895629903401409975849644667) : ℚ),
    ((((128538971723034028850441423920915 * 10 ^ 40 + 4061268024851674913159171835176999829497) *
      10 ^ 40 + 8739363370933291963110065715623217768409) * 10 ^ 104) /
      ((116740833482031626680986144453264 * 10 ^ 40 + 1435554562674028624464530993440398744283) *
      10 ^ 40 + 2345846608028298543301133803325283214889) : ℚ),
    ((((42110687487250428292726521627731641 * 10 ^ 40 + 9301945392625150270150197204476370557745)
      * 10 ^ 40 + 7484628022974444678847130724518435788572) * 10 ^ 80) /
      ((2224524733360613324967818450 * 10 ^ 40 + 2994367948218576459700536681929789828288) * 10 ^
      40 + 3493060954793498890957207666567642776791) : ℚ),
    ((((6707466172071935956487397219305248158197 * 10 ^ 40 +
      8910371125932124887250034456094617963048) * 10 ^ 40 +
      8722175108090842915637007718676212361344) * 10 ^ 56) / ((54569870803940009414794969 * 10 ^
      40 + 1992646832784582683715597580942000616278) * 10 ^ 40 +
      3577751856033895355189426450695021539979) : ℚ),
    ((((720936487616816663627270453892971687 * 10 ^ 40 + 5669867028285914335803909734504874556997)
      * 10 ^ 40 + 1824668099490773854529524009342619960592) * 10 ^ 38) / ((1249911147849011874179
      * 10 ^ 40 + 3208547897268210096032518280253348496314) * 10 ^ 40 +
      9929764258271055999801992474093559060481) : ℚ),
    ((((84056272408747408210367081554281641 * 10 ^ 40 + 5011758381800975173768170245725267766361)
      * 10 ^ 40 + 3212397196760029264922247212994562083584) * 10 ^ 20) / ((38105126956344277343 *
      10 ^ 40 + 3353044670085526183325758304840175149421) * 10 ^ 40 +
      5455152803036230228263048901326611399929) : ℚ),
    ((((10514 * 10 ^ 40 + 6057271009065470748110246271374715239213) * 10 ^ 40 +
      9063606676921303440228477444629884899888) * 10 ^ 10) /
      (2766005973350134808605671144626584813 * 10 ^ 40 + 3672243472739530485996866061077341783121)
      : ℚ),
    (1 : ℚ)]

private theorem slowOpBoard_resolvent_coeffs :
    slowOpBoardLTI.resolventOk = true ∧ slowOpBoardLTI.charCoeffs = slowOpBoardChi ∧
      slowOpBoardLTI.numCoeffs 0 0 = slowOpBoardNum := by
  decide +kernel

private theorem slowOpBoard_dc_check :
    slowOpBoardLTI.dcCheck = true ∧ slowOpBoardLTI.dcGain =
    [[7633440457501511101878090276/82459328340380121935796299]] := by
  refine ⟨dcCheck_of_resolventOk slowOpBoard_resolvent_coeffs.1 slowOpBoard_resolvent_coeffs.2.1
    (by decide +kernel), ?_⟩
  rw [dcGain_of_num_chi (by omega) rfl slowOpBoard_resolvent_coeffs.2.2
    slowOpBoard_resolvent_coeffs.2.1]
  decide +kernel

private theorem slowOpBoard_gainNum_eq : slowOpBoardLTI.gainNum 0 0 = slowOpBoardGainNum := by
  rw [RatLTI.gainNum, slowOpBoard_resolvent_coeffs.2.2]
  decide +kernel

private theorem slowOpBoard_gainDen_eq : slowOpBoardLTI.gainDen = slowOpBoardGainDen := by
  rw [RatLTI.gainDen, slowOpBoard_resolvent_coeffs.2.1]
  decide +kernel

private theorem slowOpBoard_rootFree_zero : rootFreeOn slowOpBoardGainDen 0 none = true := by
  decide +kernel

private theorem slowOpBoardBands_edges : slowOpBoardBands.all bandEdgesOk = true := by
  decide +kernel

private theorem slowOpBoard_bands_nonneg_1 :
    (slowOpBoardBands.take 2).all
      (bandNonnegOk slowOpBoardGainNum slowOpBoardGainDen) = true := by
  decide +kernel

private theorem slowOpBoard_bands_nonneg_2 :
    ((slowOpBoardBands.drop 2).take 2).all
      (bandNonnegOk slowOpBoardGainNum slowOpBoardGainDen) = true := by
  decide +kernel

private theorem slowOpBoard_bands_nonneg_3 :
    ((slowOpBoardBands.drop 4).take 2).all
      (bandNonnegOk slowOpBoardGainNum slowOpBoardGainDen) = true := by
  decide +kernel

private theorem slowOpBoard_bands_nonneg_4 :
    (slowOpBoardBands.drop 6).all
      (bandNonnegOk slowOpBoardGainNum slowOpBoardGainDen) = true := by
  decide +kernel

private theorem slowOpBoard_bands_nonneg :
    slowOpBoardBands.all (bandNonnegOk slowOpBoardGainNum slowOpBoardGainDen) = true := by
  refine list_all_of_take_drop 2 slowOpBoard_bands_nonneg_1 ?_
  refine list_all_of_take_drop 2 slowOpBoard_bands_nonneg_2 ?_
  rw [List.drop_drop]
  refine list_all_of_take_drop 2 slowOpBoard_bands_nonneg_3 ?_
  rw [List.drop_drop]
  exact slowOpBoard_bands_nonneg_4

/-- The kernel checks on `slowOpBoardLTI` in one evaluation: the DC gain and the gain checks of the
stop-band bands `slowOpBoardBands`. -/
theorem slowOpBoard_checks :
    (slowOpBoardLTI.dcCheck = true ∧ slowOpBoardLTI.dcGain =
    [[7633440457501511101878090276/82459328340380121935796299]]) ∧
      slowOpBoardBands.all (·.check slowOpBoardLTI 0) = true :=
  ⟨slowOpBoard_dc_check,
    List.all_eq_true.2 fun b hb =>
      check_of_bandNonnegOk (G := slowOpBoardLTI) (j := 0) (N := slowOpBoardGainNum)
        (Q := slowOpBoardGainDen) slowOpBoard_resolvent_coeffs.1 slowOpBoard_gainNum_eq
        slowOpBoard_gainDen_eq slowOpBoard_rootFree_zero
        (List.all_eq_true.1 slowOpBoardBands_edges b hb)
        (List.all_eq_true.1 slowOpBoard_bands_nonneg b hb)⟩

/-- The DC gain of the corner `slowOpBoardText`:
`H 0 = 7633440457501511101878090276/82459328340380121935796299 ≈ 92.5722` (`39.3296 dB`),
exactly. -/
theorem slowOpBoardGain_zero : slowOpBoardGain 0 =
    ((7633440457501511101878090276/82459328340380121935796299 : ℚ) : ℝ) :=
  (slowOpBoardGain_eq 0).trans
    (norm_hzGain_zero slowOpBoard_checks.1.1 slowOpBoard_checks.1.2 (by norm_num))

/-- The bands of `slowOpBoardBands` cover the stop band `[4.53 MHz, ∞)`, and their upper bounds
against the levels. -/
theorem slowOpBoard_levels :
    coversFrom 4530000 slowOpBoardBands = true ∧
      slowOpBoardBands.all (fun b => dbLe (b.hi ^ 2 /
    (7633440457501511101878090276/82459328340380121935796299) ^ 2) (-(847/20))) = true ∧
      slowOpBoardBands.all (fun b => dbLe (b.hi ^ 2 / 1 ^ 2) (-(151/50))) = true ∧
      slowOpBoardBands.all (fun b => decide (b.hi ≤
    (7633440457501511101878090276/82459328340380121935796299) / 100)) = true ∧
      slowOpBoardBands.all (fun b => decide (b.hi ≤ 1)) = true := by
  decide +kernel

/-- **Both stop-band readings hold at this corner** (slow joint corner, `50 Ω` generator): from
`4.53 MHz` on, the gain is at least `40 dB` below the DC gain and at most unity (`0 dB`) at the
op-amp output. -/
public theorem slowOpBoard_stopband {f : ℝ} (h : 4530000 ≤ f) :
    slowOpBoardGain f ≤ slowOpBoardGain 0 / 100 ∧ slowOpBoardGain f ≤ 1 := by
  have hf := exists_mem_of_coversFrom slowOpBoard_levels.1 (by simpa using h)
  have hT : ∀ b ∈ slowOpBoardBands, b.check slowOpBoardLTI 0 = true := List.all_eq_true.1
    slowOpBoard_checks.2
  rw [slowOpBoardGain_zero, slowOpBoardGain_eq]
  refine ⟨?_, ?_⟩
  · simpa using norm_le_of_cover hT (List.all_eq_true.1 slowOpBoard_levels.2.2.2.1) hf
  · simpa using norm_le_of_cover hT (List.all_eq_true.1 slowOpBoard_levels.2.2.2.2) hf

/-- **The margins at this corner** (slow joint corner, `50 Ω` generator): from `4.53 MHz` on, the
gain is at least `42.35 dB` below the DC gain and at least `3.02 dB` below unity. -/
theorem slowOpBoard_stopband_db {f : ℝ} (h : 4530000 ≤ f) :
    slowOpBoardGain f ≤ (10 : ℝ) ^ (((-(847/20) : ℚ) : ℝ) / 20) * slowOpBoardGain 0 ∧
      slowOpBoardGain f ≤ (10 : ℝ) ^ (((-(151/50) : ℚ) : ℝ) / 20) := by
  have hf := exists_mem_of_coversFrom slowOpBoard_levels.1 (by simpa using h)
  have hT : ∀ b ∈ slowOpBoardBands, b.check slowOpBoardLTI 0 = true := List.all_eq_true.1
    slowOpBoard_checks.2
  rw [slowOpBoardGain_zero, slowOpBoardGain_eq]
  refine ⟨?_, ?_⟩
  · exact norm_le_db_of_cover hT (List.all_eq_true.1 slowOpBoard_levels.2.1) (by norm_num) hf
  · simpa using norm_le_db_of_cover (g₀ := 1) hT (List.all_eq_true.1 slowOpBoard_levels.2.2.1)
      (by norm_num) hf

end CslibFrontierTests.TIDA060021Tolerance
