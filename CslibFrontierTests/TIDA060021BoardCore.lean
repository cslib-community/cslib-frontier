/-
Copyright (c) 2026 Matthew Doty, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.LinearAlgebra.FrequencyCertificate
public import CslibFrontierTests.TIDA060021
import Mathlib.Analysis.Real.Pi.Bounds

/-! # TIDA-060021 board frequency certificates: shared helpers and data

Shared decibel/witness-point lemmas, factored Sturm band-check helpers, and the transfer-function
polynomials and gain-band tables used by `CslibFrontierTests.TIDA060021Board` and its split
certificate modules.
-/

namespace CslibFrontierTests.TIDA060021Board

open Set Matrix Real Polynomial Cslib.LinearAlgebra Cslib.RealRoot CslibFrontierTests.TIDA060021

/-! ### Decibel levels on sections of a band list -/

variable {n m : ℕ} {G : RatLTI n m 1} {j : Fin m} {T : List GainBand}

/-- A common upper bound `c` of the checked bands of a section bounds the gain on it. -/
public theorem norm_le_of_cover {c : ℚ} (hT : ∀ b ∈ T, b.check G j = true)
    (hc : ∀ b ∈ T, decide (b.hi ≤ c) = true) {f : ℝ} (hf : ∃ b ∈ T, b.Mem f) :
    ‖hzGain G.toSystem j f‖ ≤ c := by
  obtain ⟨b, hb, hm⟩ := hf
  exact (GainBand.bounds_of_check (hT b hb) hm).2.trans
    (by exact_mod_cast of_decide_eq_true (hc b hb))

/-- If every checked band of a section has `hi² / g₀² ≤ 10 ^ (L / 10)`, the gain on the section
is at most `10 ^ (L / 20) g₀`. -/
public theorem norm_le_db_of_cover {g₀ L : ℚ} (hT : ∀ b ∈ T, b.check G j = true)
    (hc : ∀ b ∈ T, dbLe (b.hi ^ 2 / g₀ ^ 2) L = true) (hg : 0 < g₀) {f : ℝ}
    (hf : ∃ b ∈ T, b.Mem f) : ‖hzGain G.toSystem j f‖ ≤ (10 : ℝ) ^ ((L : ℝ) / 20) * g₀ :=
  le_db_of_bands (y := fun f => ‖hzGain G.toSystem j f‖) (fun _ => norm_nonneg _)
    (fun b hb _ hm => (GainBand.bounds_of_check (hT b hb) hm).2) hc hg hf

/-- If every checked band of a section has `10 ^ (L / 10) ≤ lo² / g₀²`, the gain on the section
is at least `10 ^ (L / 20) g₀`. -/
public theorem db_le_norm_of_cover {g₀ L : ℚ} (hT : ∀ b ∈ T, b.check G j = true)
    (hc : ∀ b ∈ T, dbGe (b.lo ^ 2 / g₀ ^ 2) L = true) (hg : 0 < g₀) {f : ℝ}
    (hf : ∃ b ∈ T, b.Mem f) : (10 : ℝ) ^ ((L : ℝ) / 20) * g₀ ≤ ‖hzGain G.toSystem j f‖ :=
  db_le_of_bands (y := fun f => ‖hzGain G.toSystem j f‖) (fun _ => norm_nonneg _)
    (fun b hb _ hm => (GainBand.bounds_of_check (hT b hb) hm).1)
    (fun b hb => by
      have hck := hT b hb
      simp only [GainBand.check, Bool.and_eq_true, decide_eq_true_eq] at hck
      exact hck.1.1.1.2)
    hc hg hf

/-- At a rational frequency `ω` (rad/s) accepted by `RatLTI.pointOk`, the squared gain at
`f = ω / (2π)` Hz is the exact rational `sqGainAt`. -/
private theorem sq_norm_hzGain_of_pointOk {B : FreqBand} {ω : ℚ} (h : G.pointOk B ω = true) :
    ‖hzGain G.toSystem j ((ω : ℝ) / (2 * π))‖ ^ 2 = G.sqGainAt 0 j ω := by
  have h2 : (2 * π * ((ω : ℝ) / (2 * π)) : ℝ) = ω := by field_simp
  rw [hzGain, h2]
  exact (G.sq_norm_eq_sqGainAt h 0 j).2.2

/-- An upper decibel level at a witness point. -/
public theorem norm_le_db_of_pointOk {B : FreqBand} {ω g₀ L : ℚ} (hω : G.pointOk B ω = true)
    (hg : 0 < g₀) (h : dbLe (G.sqGainAt 0 j ω / g₀ ^ 2) L = true) :
    ‖hzGain G.toSystem j ((ω : ℝ) / (2 * π))‖ ≤ (10 : ℝ) ^ ((L : ℝ) / 20) * g₀ :=
  le_db_of_sq_le (norm_nonneg _) (sq_norm_hzGain_of_pointOk hω).le hg h

/-- A lower decibel level at a witness point. -/
public theorem db_le_norm_of_pointOk {B : FreqBand} {ω g₀ L : ℚ} (hω : G.pointOk B ω = true)
    (hg : 0 < g₀) (h : dbGe (G.sqGainAt 0 j ω / g₀ ^ 2) L = true) :
    (10 : ℝ) ^ ((L : ℝ) / 20) * g₀ ≤ ‖hzGain G.toSystem j ((ω : ℝ) / (2 * π))‖ :=
  db_le_of_le_sq (norm_nonneg _) (sq_norm_hzGain_of_pointOk hω).ge hg h

/-- A strict lower bound at a witness point. -/
public theorem lt_norm_of_pointOk {B : FreqBand} {ω c : ℚ} (hω : G.pointOk B ω = true) (hc : 0 ≤ c)
    (h : c ^ 2 < G.sqGainAt 0 j ω) : (c : ℝ) < ‖hzGain G.toSystem j ((ω : ℝ) / (2 * π))‖ := by
  have hsq := sq_norm_hzGain_of_pointOk (j := j) hω
  have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
  refine (pow_lt_pow_iff_left₀ hc' (norm_nonneg _) two_ne_zero).1 ?_
  rw [hsq]
  exact_mod_cast h

/-- The passband witness frequency `6534320 / (2π) Hz` is below `1.04 MHz`. -/
public theorem witness_le_1040000 : 6534320 / (2 * π) ≤ 1040000 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Real.pi_gt_d4]

/-- The stopband witness frequency `28462896 / (2π) Hz` is at least `4.53 MHz`. -/
public theorem le_stop_witness : 4530000 ≤ 28462896 / (2 * π) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [Real.pi_lt_d4]

/-! ### Factored gain-band checks -/

/-- If a polynomial has no real roots on `[0, ∞)` (`rootFreeOn Q 0 none = true`), then
`rootFreeIcc Q a b = true` on every closed subinterval `0 ≤ a ≤ b`. -/
private theorem rootFreeIcc_of_rootFreeOn_zero_none {Q : List ℚ}
    (h0 : rootFreeOn Q 0 none = true) {a b : ℚ} (ha : 0 ≤ a) (hab : a ≤ b) :
    rootFreeIcc Q a b = true := by
  set p : ℝ[X] := (ofCoeffList Q).map (algebraMap ℚ ℝ)
  have hno : ∀ x : ℝ, 0 ≤ x → p.eval x ≠ 0 := fun x hx =>
    eval_ne_zero_of_rootFreeOn h0 ⟨by simpa using hx, fun _ h => by simp at h⟩
  have hp : p ≠ 0 := fun h => hno 0 le_rfl (by simp [h])
  have hgcd : ∀ x : ℝ, 0 ≤ x →
      (open Classical in EuclideanDomain.gcd p (derivative p)).eval x ≠ 0 := by
    classical
    intro x hx hgx
    obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left p (derivative p)
    exact hno x hx (by rw [hq, eval_mul, hgx, zero_mul])
  have heval : ∀ q : ℚ, 0 ≤ q → evalAt Q q ≠ 0 := fun q hq he =>
    hno (q : ℝ) (by exact_mod_cast hq) (by
      rw [eval_map_algebraMap, aeval_ratCast]
      exact_mod_cast he)
  have hvar : ∀ q : ℚ, 0 ≤ q →
      sturmVariationsList (sturmSeqList Q) q = sturmReducedVariations p (q : ℝ) := fun q hq => by
    rw [sturmVariationsList_eq_sturmVariations,
      sturmVariations_eq_sturmReducedVariations hp (hgcd (q : ℝ) (by exact_mod_cast hq))]
  have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have hsub := sturmReducedVariations_sub_eq_card_roots_Ioc hp habR
  have hanti := sturmReducedVariations_antitone hp habR
  have hcard : (p.roots.toFinset.filter (fun r => (a : ℝ) < r ∧ r ≤ (b : ℝ))).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro r hr
    simp only [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp, IsRoot.def] at hr
    exact hno r (haR.trans hr.2.1.le) hr.1
  have hveq : sturmVariationsList (sturmSeqList Q) a = sturmVariationsList (sturmSeqList Q) b := by
    rw [hvar a ha, hvar b (ha.trans hab)]
    omega
  simp only [rootFreeIcc, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq]
  exact ⟨⟨⟨hab, heval a ha⟩, heval b (ha.trans hab)⟩, hveq⟩

/-- If `rootFreeOn Q 0 none = true`, then `rootFreeOn Q a hi = true` on every nonnegative band
with `0 ≤ a` and `∀ b ∈ hi, a ≤ b`. -/
private theorem rootFreeOn_of_rootFreeOn_zero_none {Q : List ℚ}
    (h0 : rootFreeOn Q 0 none = true) {a : ℚ} (ha : 0 ≤ a)
    {hi : Option ℚ} (hhi : ∀ b ∈ hi, a ≤ b) :
    rootFreeOn Q a hi = true := by
  cases hi with
  | none =>
    exact rootFreeIcc_of_rootFreeOn_zero_none h0 ha (le_max_left _ _)
  | some b =>
    exact rootFreeIcc_of_rootFreeOn_zero_none h0 ha (hhi b rfl)

/-- Pure-rational edge sanity check for a gain band (nonnegativity and ordered endpoints). -/
@[expose] public def bandEdgesOk (b : GainBand) : Bool :=
  let B := b.toFreqBand
  decide (0 ≤ b.flo) && decide (0 ≤ b.lo) && decide (b.lo ≤ b.hi) && decide (0 ≤ B.lo) &&
    B.sqHi.all fun u => decide (B.lo * B.lo ≤ u)

/-- The two `nonnegOn` polynomial Sturm checks of a gain band against precomputed gain numerator
`N` and gain denominator `Q`. -/
@[expose] public def bandNonnegOk (N Q : List ℚ) (b : GainBand) : Bool :=
  let B := b.toFreqBand
  nonnegOn (CoeffList.sub N (CoeffList.smul (b.lo ^ 2) Q)) (B.lo * B.lo) B.sqHi &&
    nonnegOn (CoeffList.sub (CoeffList.smul (b.hi ^ 2) Q) N) (B.lo * B.lo) B.sqHi

/-- Assemble `GainBand.check G j b = true` from a single resolvent check, precomputed `N = gainNum`,
`Q = gainDen`, global `rootFreeOn Q 0 none = true`, edge sanity, and `bandNonnegOk N Q b`. -/
public theorem check_of_bandNonnegOk {n m : ℕ} {G : RatLTI n m 1} {j : Fin m}
    {N Q : List ℚ} (hres : G.resolventOk = true)
    (hnum : G.gainNum 0 j.val = N) (hden : G.gainDen = Q)
    (hrf : rootFreeOn Q 0 none = true) {b : GainBand}
    (hedges : bandEdgesOk b = true) (hnn : bandNonnegOk N Q b = true) :
    b.check G j = true := by
  simp only [bandEdgesOk, Bool.and_eq_true, decide_eq_true_eq, Option.all_eq_true] at hedges
  obtain ⟨⟨⟨⟨hflo, hlo⟩, hlohi⟩, hBlo⟩, hsq⟩ := hedges
  simp only [bandNonnegOk, Bool.and_eq_true] at hnn
  have hrfB : rootFreeOn Q (b.toFreqBand.lo * b.toFreqBand.lo) b.toFreqBand.sqHi = true :=
    rootFreeOn_of_rootFreeOn_zero_none hrf (mul_self_nonneg _) fun u hu => by
      simpa using hsq u hu
  simp only [GainBand.check, RatLTI.gainGe, RatLTI.gainLe, Fin.val_zero, hres, hnum, hden, hrfB,
    hnn.1, hnn.2, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨hflo, hlo⟩, hlohi⟩, ⟨⟨⟨trivial, hBlo⟩, trivial⟩, trivial⟩⟩,
    ⟨⟨⟨trivial, hBlo⟩, trivial⟩, trivial⟩⟩

/-- Assemble `l.all p = true` from three contiguous slices `take 12`, `(drop 12).take 12`, and
`drop 24`. -/
public theorem list_all_of_three_slices {α : Type*} {p : α → Bool} {l : List α}
    (h1 : (l.take 12).all p = true) (h2 : ((l.drop 12).take 12).all p = true)
    (h3 : (l.drop 24).all p = true) : l.all p = true := by
  have h23 : (l.drop 12).all p = true := by
    rw [← List.take_append_drop 12 (l.drop 12), List.all_append, Bool.and_eq_true, List.drop_drop]
    exact ⟨h2, h3⟩
  rw [← List.take_append_drop 12 l, List.all_append, Bool.and_eq_true]
  exact ⟨h1, h23⟩

/-- Assemble `l.all p = true` from four slices of 3 elements each (for a 12-element chunk). -/
public theorem list_all_of_four_triples {α : Type*} {p : α → Bool} {l : List α}
    (h1 : (l.take 3).all p = true) (h2 : ((l.drop 3).take 3).all p = true)
    (h3 : ((l.drop 6).take 3).all p = true) (h4 : (l.drop 9).all p = true) :
    l.all p = true := by
  have h34 : (l.drop 6).all p = true := by
    rw [← List.take_append_drop 3 (l.drop 6), List.all_append, Bool.and_eq_true, List.drop_drop]
    exact ⟨h3, h4⟩
  have h234 : (l.drop 3).all p = true := by
    rw [← List.take_append_drop 3 (l.drop 3), List.all_append, Bool.and_eq_true, List.drop_drop]
    exact ⟨h2, h34⟩
  rw [← List.take_append_drop 3 l, List.all_append, Bool.and_eq_true]
  exact ⟨h1, h234⟩

/-! ### Rational transfer-function polynomials and gain bands -/

/-- The coefficients, from `s⁰` up, of the numerator of the transfer function of `boardLTI`. -/
@[expose] public def boardNum : List ℚ := [(156456100308057954134557396484375 * 10 ^ 88 /
    503619269670956242549533274113863549313 : ℚ), (40691092131904649633102504189453125 * 10 ^ 77 /
    215836829858981246806942831763084378277 : ℚ), (603899957812055665109830842614404296875 * 10 ^
    64 / 215836829858981246806942831763084378277 : ℚ), (-10758013647768137259345854646388671875 *
    10 ^ 56 / 71945609952993748935647610587694792759 : ℚ),
    (-239371360124176863882792751276220703125 * 10 ^ 44 / 400439387493471700940524734254330943 :
    ℚ), (-6156309011236837546217857787924609375 * 10 ^ 38 / 10277944278999106990806801512527827537
    : ℚ), (1992509537310938062658543013828125 * 10 ^ 30 / 126888200975297617170454339660837377 :
    ℚ), (388327690674991977540625 * 10 ^ 26 / 917811841747869254128438945449 : ℚ), (80335635659375
    * 10 ^ 20 / 245879493209701118586819 : ℚ)]

/-- The coefficients, from `s⁰` up, of the characteristic polynomial of `boardLTI`. -/
@[expose] public def boardChi : List ℚ := [(3000677033596204071431437109375 * 10 ^ 86 /
    4304438202315865320936181830033021789 : ℚ), (11475000992713735643087165578207421875 * 10 ^ 75
    / 503619269670956242549533274113863549313 : ℚ), ((10 ^ 22 * 5173056377540635020855 +
    5986981323927587890625) * 10 ^ 62 / 1510857809012868727648599822341590647939 : ℚ), ((10 ^ 23 *
    45911195415299869881322 + 28993463466091916015625) * 10 ^ 52 /
    167873089890318747516511091371287849771 : ℚ), ((10 ^ 24 * 934747754199416152825364 +
    263730269043306383203125) * 10 ^ 42 / 71945609952993748935647610587694792759 : ℚ), ((10 ^ 26 *
    18289892860298928638735920 + 59704485008161074223046875) * 10 ^ 32 /
    1510857809012868727648599822341590647939 : ℚ), ((10 ^ 25 * 29800318289074578005825889 +
    9831155776058805286796875) * 10 ^ 23 / 55957696630106249172170363790429283257 : ℚ), ((10 ^ 24
    * 7718462463039932287663350 + 74470325763541762853125) * 10 ^ 16 /
    55957696630106249172170363790429283257 : ℚ), ((10 ^ 22 * 16129193463457002095727 +
    3885120283696028342225) * 10 ^ 10 / 726723332858522716521693036239341341 : ℚ),
    (887841608378749701472501977946 * 10 ^ 6 / 419667051553666782866227227 : ℚ), (1 : ℚ)]

/-- The gain bands of `boardLTI`. -/
@[expose] public def boardBands : List GainBand := [
  ⟨0, some 100000, (44479/1000 : ℚ), (22287/500 : ℚ)⟩,
  ⟨100000, some 200000, (11061/250 : ℚ), (22249/500 : ℚ)⟩,
  ⟨200000, some 300000, (43833/1000 : ℚ), (44263/1000 : ℚ)⟩,
  ⟨300000, some 400000, (43223/1000 : ℚ), (10963/250 : ℚ)⟩,
  ⟨400000, some 500000, (5299/125 : ℚ), (21621/500 : ℚ)⟩,
  ⟨500000, some 600000, (5166/125 : ℚ), (4241/100 : ℚ)⟩,
  ⟨600000, some 700000, (8007/200 : ℚ), (41347/1000 : ℚ)⟩,
  ⟨700000, some 720000, (159/4 : ℚ), (40053/1000 : ℚ)⟩,
  ⟨720000, some 800000, (19263/500 : ℚ), (4971/125 : ℚ)⟩,
  ⟨800000, some 900000, (1473/40 : ℚ), (4818/125 : ℚ)⟩,
  ⟨900000, some 1040000, (17081/500 : ℚ), (36843/1000 : ℚ)⟩,
  ⟨1040000, some 1100000, (3293/100 : ℚ), (1709/50 : ℚ)⟩,
  ⟨1100000, some 1160000, (6329/200 : ℚ), (32947/1000 : ℚ)⟩,
  ⟨1160000, some 1170000, (15713/500 : ℚ), (15831/500 : ℚ)⟩,
  ⟨1170000, some 1200000, (769/25 : ℚ), (31443/1000 : ℚ)⟩,
  ⟨1200000, some 1300000, (28449/1000 : ℚ), (30777/1000 : ℚ)⟩,
  ⟨1300000, some 1400000, (2601/100 : ℚ), (14233/500 : ℚ)⟩,
  ⟨1400000, some 1500000, (5869/250 : ℚ), (26027/1000 : ℚ)⟩,
  ⟨1500000, some 1750000, (3429/200 : ℚ), (5873/250 : ℚ)⟩,
  ⟨1750000, some 2000000, (5877/500 : ℚ), (17159/1000 : ℚ)⟩,
  ⟨2000000, some 2500000, (26519/5000 : ℚ), (5883/500 : ℚ)⟩,
  ⟨2500000, some 3000000, (1287/500 : ℚ), (53093/10000 : ℚ)⟩,
  ⟨3000000, some 3500000, (13759/10000 : ℚ), (3221/1250 : ℚ)⟩,
  ⟨3500000, some 4000000, (79793/100000 : ℚ), (6887/5000 : ℚ)⟩,
  ⟨4000000, some 4530000, (48051/100000 : ℚ), (79877/100000 : ℚ)⟩,
  ⟨4530000, some 4620000, (44353/100000 : ℚ), (24051/50000 : ℚ)⟩,
  ⟨4620000, some 5000000, (32163/100000 : ℚ), (44401/100000 : ℚ)⟩,
  ⟨5000000, some 6000000, (15361/100000 : ℚ), (32197/100000 : ℚ)⟩,
  ⟨6000000, some 8000000, (24081/500000 : ℚ), (7689/50000 : ℚ)⟩,
  ⟨8000000, some 10000000, (9837/500000 : ℚ), (24107/500000 : ℚ)⟩,
  ⟨10000000, some 15000000, (39013/10000000 : ℚ), (1231/62500 : ℚ)⟩,
  ⟨15000000, some 20000000, (1247/1000000 : ℚ), (19527/5000000 : ℚ)⟩,
  ⟨20000000, some 30000000, (2529/10000000 : ℚ), (12483/10000000 : ℚ)⟩,
  ⟨30000000, some 50000000, (33511/1000000000 : ℚ), (25317/100000000 : ℚ)⟩,
  ⟨50000000, some 100000000, (5837/5000000000 : ℚ), (8387/250000000 : ℚ)⟩,
  ⟨100000000, none, 0, (11691/10000000000 : ℚ)⟩]

/-- Precomputed gain numerator `sqAbsImag boardNum` in `u = ω²`. -/
@[expose] public def boardGainNum : List ℚ := [
    (((2447851132360509225064315) * 10 ^ 40 + 4065767115406192403886153293609619140625) *
      10 ^ 176 /
      ((25363236878390734625774756701698929215) * 10 ^ 40 +
      291378047967017591431589386153982771969) : ℚ),
    (((5921324909681570518977563806475) * 10 ^ 40 + 3386258201545821268028997936248779296875) *
      10 ^ 153 /
      ((32609875986502373090281830045041480419) * 10 ^ 40 +
      3231771775957594046126329210769406421103) : ℚ),
    (((3494801751640225007924141322558733328) * 10 ^ 40 +
      4209723400055507031542713642120361328125) * 10 ^ 128 /
      ((358350285565960143849250879615840444) * 10 ^ 40 +
      1683865623911621912594794826491971499133) : ℚ),
    (((564898003252579764713505313191770108971) * 10 ^ 40 +
      3057704256430091721103773593902587890625) * 10 ^ 109 /
      ((4658553712357481870040261435005925774) * 10 ^ 40 +
      1890253110851084863732332744395629488729) : ℚ),
    ((((8) * 10 ^ 40 + 4412613248629879095816211323010385908255) * 10 ^ 40 +
      225260228260586318040578365325927734375) * 10 ^ 88 /
      ((665507673193925981434323062143703682) * 10 ^ 40 +
      270036158693012123390333249199375641247) : ℚ),
    (((25051485966309139359084560153339913) * 10 ^ 40 +
      3486741816663786434086671454620361328125) * 10 ^ 75 /
      ((10563613860221047324354334319741328) * 10 ^ 40 +
      2861429145376079557514132273796815486369) : ℚ),
    (((2268606306453834482434554757) * 10 ^ 40 + 1544474361314597643449819488092041015625) *
      10 ^ 60 /
      ((1610061554674751916530153074187) * 10 ^ 40 +
      642106604045934473336002763644840240129) : ℚ),
    (((4950834) * 10 ^ 40 + 9551432236321198604906438602373681640625) * 10 ^ 51 /
      ((6479835206558583042) * 10 ^ 40 + 1319016863686008913036708676927015216277) : ℚ),
    (6453814356795844091025390625 * 10 ^ 40 /
      60456725181059458483294423542097125071640538761 : ℚ)]
/-- Precomputed gain denominator `sqAbsImag boardChi` in `u = ω²`. -/
@[expose] public def boardGainDen : List ℚ := [
    (((900406265995171481760) * 10 ^ 40 + 6268831362365131915832510595855712890625) * 10 ^ 172 /
      ((1852818823755623831234915384739493) * 10 ^ 40 +
      6967659535250782892657712878178548760521) : ℚ),
    (((10598810351221667607673903645344754) * 10 ^ 40 +
      5183016727702607678110063977813720703125) * 10 ^ 149 /
      ((25363236878390734625774756701698929215) * 10 ^ 40 +
      291378047967017591431589386153982771969) : ℚ),
    ((((20219) * 10 ^ 40 + 7186651256672230670799850988254885948679) * 10 ^ 40 +
      2533062856899168607832492923736572265625) * 10 ^ 124 /
      ((1886521751285261253156800085250333577) * 10 ^ 40 +
      9773738863071926928288300036986659875601) : ℚ),
    (-((((664438279286) * 10 ^ 40 + 7976301223751486037154477422604356479581) * 10 ^ 40 +
      9103452218673315168585665294647216796875) * 10 ^ 104) /
      ((76089710635172203877324270105096787645) * 10 ^ 40 +
      874134143901052774294768158461948315907) : ℚ),
    ((((986402428140217) * 10 ^ 40 + 7862578947124372967909157480738815011779) * 10 ^ 40 +
      7371461327422937012914452115325927734375) * 10 ^ 84 /
      ((92905629591174852109065042863366041) * 10 ^ 40 +
      806928124717827903265317177238659277553) : ℚ),
    ((((322845245040798403226) * 10 ^ 40 + 9690937084881187191432019731102015806130) * 10 ^ 40 +
      7680363460458831910955966574554443359375) * 10 ^ 64 /
      ((20751739264137873784724800937753669357) * 10 ^ 40 +
      7511127493791196211171300406853258631611) : ℚ),
    ((((522182329035833443234) * 10 ^ 40 + 2793082009014539424618487431768556144625) * 10 ^ 40 +
      5841559397897068009574976137615966796875) * 10 ^ 46 /
      ((8454412292796911541924918900566309738) * 10 ^ 40 +
      3430459349322339197143863128717994257323) : ℚ),
    ((((7787747214125914) * 10 ^ 40 + 9994760377098492547204750285318761934698) * 10 ^ 40 +
      566654549736166551196928173774580078125) * 10 ^ 32 /
      ((313126381214700427478700700020974434) * 10 ^ 40 +
      7534461457382308859153476412174740528049) : ℚ),
    ((((989221713) * 10 ^ 40 + 3953737610482243217096153338223760594354) * 10 ^ 40 +
      9585487954246623401004377598783977025625) * 10 ^ 20 /
      ((6390334310504090356708177551448457) * 10 ^ 40 +
      8521111458313924670594968906370913072001) : ℚ),
    (((4727565287624726811370) * 10 ^ 40 + 60387875830178730234372686794809160695) * 10 ^ 11 /
      ((12839179650245630) * 10 ^ 40 + 1703573726448394774557152448224363846641) : ℚ),
    (1 : ℚ)]
/-- The coefficients, from `s⁰` up, of the numerator of the transfer function of `idealLTI`. -/
@[expose] public def idealNum : List ℚ := [(782280501540289770672786982421875 * 10 ^ 87 /
    224557509853283519405203148197956474369 : ℚ), (203455460659523248165512520947265625 * 10 ^ 76
    / 96238932794264365459372777799124203301 : ℚ), (3019499789060278325549154213072021484375 * 10
    ^ 63 / 96238932794264365459372777799124203301 : ℚ), (-53790068238840686296729273231943359375 *
    10 ^ 55 / 32079644264754788486457592599708067767 : ℚ), (-(10 ^ 20 * 131654248068297275135 +
    53601320192138671875) * 10 ^ 43 / 1964059852944170723660668934676004149 : ℚ),
    (-30781545056184187731089288939623046875 * 10 ^ 37 / 4582806323536398355208227514244009681 :
    ℚ), (9962547686554690313292715069140625 * 10 ^ 29 / 56577855846128374755657129805481601 : ℚ),
    (1941638453374959887703125 * 10 ^ 25 / 409240777922210100325667581737 : ℚ), (401678178296875 *
    10 ^ 19 / 109634579223373226036547 : ℚ)]

/-- The coefficients, from `s⁰` up, of the characteristic polynomial of `idealLTI`. -/
@[expose] public def idealChi : List ℚ := [(521807180230806148223086291015625 * 10 ^ 85 /
    74852503284427839801734382732652158123 : ℚ), (161681902518251330846831803536783203125 * 10 ^
    74 / 673672529559850558215609444593869423107 : ℚ), ((10 ^ 22 * 7947315769636972996790 +
    8077415232963623046875) * 10 ^ 61 / 224557509853283519405203148197956474369 : ℚ), ((10 ^ 24 *
    191762667800922319452994 + 845805952566957021484375) * 10 ^ 51 /
    673672529559850558215609444593869423107 : ℚ), ((10 ^ 24 * 8827488642241300679678181 +
    635625275460813747265625) * 10 ^ 42 / 673672529559850558215609444593869423107 : ℚ), ((10 ^ 25
    * 8188943139719222432447841 + 9160457817486681020234375) * 10 ^ 33 /
    673672529559850558215609444593869423107 : ℚ), ((10 ^ 25 * 39961014105384627491285540 +
    3709892281372769138203125) * 10 ^ 23 / 74852503284427839801734382732652158123 : ℚ), ((10 ^ 24
    * 3446880946814395058390388 + 499821082574958568028125) * 10 ^ 16 /
    24950834428142613267244794244217386041 : ℚ), ((10 ^ 23 * 55427898180287970746205 +
    22819347916722264749725) * 10 ^ 10 / 24950834428142613267244794244217386041 : ℚ),
    (224565725063920510118828358981166 * 10 ^ 6 / 106099460942795211195543447117 : ℚ), (1 : ℚ)]

/-- The gain bands of `idealLTI`. -/
@[expose] public def idealBands : List GainBand := [
  ⟨0, some 100000, (9959/200 : ℚ), (49983/1000 : ℚ)⟩,
  ⟨100000, some 200000, (49297/1000 : ℚ), (6227/125 : ℚ)⟩,
  ⟨200000, some 300000, (1212/25 : ℚ), (24659/500 : ℚ)⟩,
  ⟨300000, some 400000, (23683/500 : ℚ), (48501/1000 : ℚ)⟩,
  ⟨400000, some 500000, (45987/1000 : ℚ), (47387/1000 : ℚ)⟩,
  ⟨500000, some 590000, (5569/125 : ℚ), (46007/1000 : ℚ)⟩,
  ⟨590000, some 600000, (44383/1000 : ℚ), (11143/250 : ℚ)⟩,
  ⟨600000, some 700000, (213/5 : ℚ), (44403/1000 : ℚ)⟩,
  ⟨700000, some 800000, (40681/1000 : ℚ), (2131/50 : ℚ)⟩,
  ⟨800000, some 900000, (38659/1000 : ℚ), (40701/1000 : ℚ)⟩,
  ⟨900000, some 1040000, (4461/125 : ℚ), (19339/500 : ℚ)⟩,
  ⟨1040000, some 1050000, (3547/100 : ℚ), (35707/1000 : ℚ)⟩,
  ⟨1050000, some 1060000, (141/4 : ℚ), (35489/1000 : ℚ)⟩,
  ⟨1060000, some 1100000, (6873/200 : ℚ), (35269/1000 : ℚ)⟩,
  ⟨1100000, some 1200000, (32083/1000 : ℚ), (34383/1000 : ℚ)⟩,
  ⟨1200000, some 1300000, (14847/500 : ℚ), (16051/500 : ℚ)⟩,
  ⟨1300000, some 1400000, (27193/1000 : ℚ), (3714/125 : ℚ)⟩,
  ⟨1400000, some 1500000, (24599/1000 : ℚ), (27211/1000 : ℚ)⟩,
  ⟨1500000, some 1750000, (3619/200 : ℚ), (24617/1000 : ℚ)⟩,
  ⟨1750000, some 2000000, (25/2 : ℚ), (1811/100 : ℚ)⟩,
  ⟨2000000, some 2500000, (11431/2000 : ℚ), (1564/125 : ℚ)⟩,
  ⟨2500000, some 3000000, (28007/10000 : ℚ), (28607/5000 : ℚ)⟩,
  ⟨3000000, some 3500000, (942/625 : ℚ), (28037/10000 : ℚ)⟩,
  ⟨3500000, some 4000000, (21959/25000 : ℚ), (15089/10000 : ℚ)⟩,
  ⟨4000000, some 4530000, (13273/25000 : ℚ), (87929/100000 : ℚ)⟩,
  ⟨4530000, some 4610000, (49463/100000 : ℚ), (13287/25000 : ℚ)⟩,
  ⟨4610000, some 5000000, (4453/12500 : ℚ), (12379/25000 : ℚ)⟩,
  ⟨5000000, some 6000000, (683/4000 : ℚ), (17831/50000 : ℚ)⟩,
  ⟨6000000, some 8000000, (53737/1000000 : ℚ), (8547/50000 : ℚ)⟩,
  ⟨8000000, some 10000000, (2199/100000 : ℚ), (26897/500000 : ℚ)⟩,
  ⟨10000000, some 15000000, (10921/2500000 : ℚ), (11007/500000 : ℚ)⟩,
  ⟨15000000, some 20000000, (13971/10000000 : ℚ), (4373/1000000 : ℚ)⟩,
  ⟨20000000, some 30000000, (7087/25000000 : ℚ), (13987/10000000 : ℚ)⟩,
  ⟨30000000, some 50000000, (18787/500000000 : ℚ), (28379/100000000 : ℚ)⟩,
  ⟨50000000, some 100000000, (1309/1000000000 : ℚ), (18807/500000000 : ℚ)⟩,
  ⟨100000000, none, 0, (13109/10000000000 : ℚ)⟩]

/-- Precomputed gain numerator `sqAbsImag idealNum` in `u = ω²`. -/
@[expose] public def idealGainNum : List ℚ := [
    (((61196278309012730626607885) * 10 ^ 40 + 1644177885154810097153832340240478515625) *
      10 ^ 174 /
      ((5042607523150752490486392568511158712) * 10 ^ 40 +
      2101183068362326223786992968604553948161) : ℚ),
    (((148033122742039262974439095161883) * 10 ^ 40 + 4656455038645531700724948406219482421875) *
      10 ^ 151 /
      ((6483352529765253202053933302371489772) * 10 ^ 40 +
      8415806802180133716297562388205855076207) : ℚ),
    (((87370043791005625198103533063968333210) * 10 ^ 40 +
      5243085001387675788567841053009033203125) * 10 ^ 126 /
      ((71245632195222562659933332993093294) * 10 ^ 40 +
      2070503371452528941937335850419844561277) : ℚ),
    ((((1) * 10 ^ 40 + 4122450081314494117837632829794252724282) * 10 ^ 40 +
      6442606410752293027594339847564697265625) * 10 ^ 107 /
      ((926193218537893314579133328910212824) * 10 ^ 40 +
      6916543828882876245185366055457979296601) : ℚ),
    ((((211) * 10 ^ 40 + 315331215746977395405283075259647706375) * 10 ^ 40 +
      5631505706514657951014459133148193359375) * 10 ^ 86 /
      ((132313316933984759225590475558601832) * 10 ^ 40 +
      988077689840410892169338007922568470943) : ℚ),
    (((626287149157728483977114003833497833) * 10 ^ 40 +
      7168545416594660852166786365509033203125) * 10 ^ 73 /
      ((2100211379904519987707785326327013) * 10 ^ 40 +
      2079175836346673188764592666792421721761) : ℚ),
    (((56715157661345862060863868928) * 10 ^ 40 + 8611859032864941086245487202301025390625) *
      10 ^ 58 /
      ((320105377214528271255568560635) * 10 ^ 40 +
      1186111747574507952017796767667549523201) : ℚ),
    (((123770873) * 10 ^ 40 + 8785805908029965122660965059342041015625) * 10 ^ 49 /
      ((1288292417802889891) * 10 ^ 40 + 3809213656169203511148712399571198149013) : ℚ),
    (161345358919896102275634765625 * 10 ^ 38 /
      12019740961486100242672936027400318582579683209 : ℚ)]
/-- Precomputed gain denominator `sqAbsImag idealChi` in `u = ω²`. -/
@[expose] public def idealGainDen : List ℚ := [
    (((27228273334042501071517281) * 10 ^ 40 + 4880622513426614321364108127593994140625) *
      10 ^ 170 /
      ((560289724794528054498488063167906523) * 10 ^ 40 +
      5789020340929147358198554774289394883129) : ℚ),
    (((3747418868267651677930576512227359143) * 10 ^ 40 +
      7648913342748513510560350666046142578125) * 10 ^ 147 /
      ((45383467708356772414377533116600428409) * 10 ^ 40 +
      8910647615260936014082936717440985533449) : ℚ),
    ((((31259837) * 10 ^ 40 + 4650071083513743434971473533314501249398) * 10 ^ 40 +
      8008061232478398103463079929351806640625) * 10 ^ 122 /
      ((45383467708356772414377533116600428409) * 10 ^ 40 +
      8910647615260936014082936717440985533449) : ℚ),
    (-((((27057553900762) * 10 ^ 40 + 5447867139442258447667045730214502307566) * 10 ^ 40 +
      9002028979147561625863130474090576171875) * 10 ^ 102) /
      ((45383467708356772414377533116600428409) * 10 ^ 40 +
      8910647615260936014082936717440985533449) : ℚ),
    ((((482028776345900478) * 10 ^ 40 + 5502605807089757771790657533420671601560) * 10 ^ 40 +
      2802840217224815011992061475982666015625) * 10 ^ 84 /
      ((45383467708356772414377533116600428409) * 10 ^ 40 +
      8910647615260936014082936717440985533449) : ℚ),
    ((((70612256967586388) * 10 ^ 40 + 467341010167143108948189429954963309422) * 10 ^ 40 +
      7988281384354579083846504821718017578125) * 10 ^ 68 /
      ((45383467708356772414377533116600428409) * 10 ^ 40 +
      8910647615260936014082936717440985533449) : ℚ),
    ((((34609617102367814217) * 10 ^ 40 + 4001417344341204822856918850687224252394) * 10 ^ 40 +
      8517679511710066297517933857427978515625) * 10 ^ 46 /
      ((560289724794528054498488063167906523) * 10 ^ 40 +
      5789020340929147358198554774289394883129) : ℚ),
    ((((4645748277983073) * 10 ^ 40 + 6509455127146181115249821306635389177455) * 10 ^ 40 +
      9835731147305927229889176165690615234375) * 10 ^ 32 /
      ((186763241598176018166162687722635507) * 10 ^ 40 +
      8596340113643049119399518258096464961043) : ℚ),
    ((((9637003596) * 10 ^ 40 + 9762643489638272680442246687326649793990) * 10 ^ 40 +
      3210736106431776633744873230988142575625) * 10 ^ 20 /
      ((62254413866058672722054229240878502) * 10 ^ 40 +
      6198780037881016373133172752698821653681) : ℚ),
    (((414832410670787423345065) * 10 ^ 40 + 2783434017148145365389112362991005254655) * 10 ^ 11 /
      ((1125709561235172648) * 10 ^ 40 + 5729038544553885646915953084398975611689) : ℚ),
    (1 : ℚ)]
end CslibFrontierTests.TIDA060021Board
