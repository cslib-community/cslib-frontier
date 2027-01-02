/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.QuasiP
public import CslibFrontier.Computability.PCP.Approximation.SetCover.AgreementReduction
public import CslibFrontier.Computability.PCP.Approximation.SetCover.FeigeRepetition
import CslibFrontier.Computability.Complexity.Classes.Time.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PCP.Approximation.MaxCSP
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import CslibFrontier.Foundations.Data.Rat.Approximation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasipolynomial `(1 - α) ln N` Set Cover inapproximability reduction

Intermediate quasipolynomial-time `(1 - α) ln N` inapproximability reduction infrastructure for
unweighted and weighted Set Cover, following the threshold framework of [Feige1998] implemented
through the agreement-soundness and explicit hypergraph partition system pipeline of
[Moshkovitz2015] and answer-size-independent parallel repetition for projection games
([DinurSteurer2014], via `FeigeRepetition.lean` and `GeneralRepetition.lean`). Cited-result
registration and primary-source verification in `CslibFrontierResults` are deferred to the
downstream Set Cover endpoint module.

## Main definitions

* `Cslib.PCP.feigeRounds`, `Cslib.PCP.feigeTarget`, `Cslib.PCP.feigeFuelExp`: `O(log log n)`
  parallel-repetition rounds, partition-system separation threshold, and `O(log n * log log n)`
  fuel exponent.
* `Cslib.PCP.feigeBoostGame`, `Cslib.PCP.feigeSetCover`, `Cslib.PCP.feigeWeightedSetCover`:
  `O(log log n)`-round parallel repetition composed with `boostProjGame`,
  `explicitPartitionSystem`, and `agreementToSetCover`.
* `Cslib.PCP.feigeClock`: Feige quasipolynomial clock
  `(n + 2) ^ (c * (log₂ (log₂ (n + 2) + 2) + 1))`.

## Main results

* `Cslib.PCP.feigeBoostGame_spec`, `Cslib.PCP.feigeSetCover_complete`,
  `Cslib.PCP.feigeSetCover_log_range`, `Cslib.PCP.feigeSetCover_log_mul_budget_le`,
  `Cslib.PCP.feigeSetCover_sound`: structural bi-regularity/simplicity, completeness,
  universe-size/log bounds, budget dominance, and `(1 - α) ln N` soundness.
* `Cslib.PCP.feigeRounds_le_log_log`, `Cslib.PCP.feigeFuelExp_le_log_log`,
  `Cslib.PCP.computableInO_feigeSetCover`, `Cslib.PCP.computableInO_feigeWeightedSetCover`,
  `Cslib.PCP.DTIME_feigeClock_subset_QP`: `n ^ O(log log n)` multi-tape computability certificates
  and containment `DTIME enc (feigeClock c) ⊆ QP enc`.
* `Cslib.PCP.feige_setCover_gap_quasipoly_inapprox`,
  `Cslib.PCP.feige_weightedSetCover_gap_quasipoly_inapprox`,
  `Cslib.PCP.feige_setCover_quasipoly_inapprox`,
  `Cslib.PCP.feige_weightedSetCover_quasipoly_inapprox`: intermediate quasipolynomial
  `(1 - α) ln N` gap-decision and `max 1 ((1 - α) ln N)` approximation inapproximability endpoints
  showing that for every `α ∈ (0, 1)`, deciding `GapSetCoverFn` / `GapWeightedSetCoverFn` in
  `PromiseP` or approximating Set Cover / Weighted Set Cover in polynomial time within factor
  `max 1 ((1 - α) ln N)` implies `NP enc ⊆ ⋃ c, DTIME enc (feigeClock c)` and `NP enc ⊆ QP enc`.

## References

* [Feige1998] U. Feige, "A Threshold of ln n for Approximating Set Cover", *J. ACM* 45(4),
  634–652, 1998 (threshold framework; paywalled text not inspected firsthand).
* [Moshkovitz2015] D. Moshkovitz, "The Projection Games Conjecture and the NP-Hardness of
  ln n-Approximating Set-Cover", *Theory of Computing* 11(7), 221–235, 2015 (Section 4.1–4.2,
  Lemmas 4.4, 4.7, 4.9, Claim 4.10, Proof of Theorem 1.2).
* [DinurSteurer2014] I. Dinur, D. Steurer, "Analytical Approach to Parallel Repetition",
  *STOC 2014*, 624–633 (arXiv:1305.1979v3, via `FeigeRepetition.lean` and
  `CslibFrontier.Computability.PCP.ParallelRepetition.DinurSteurer.GeneralRepetition`).
* Reuses in-repo Apache-2.0 `cslib-frontier` modules authored by Samuel Schlesinger, Karn Seth
  (`QuasiP.lean`, `PolyTime.lean`), Erik Demaine (`MaxCSP.lean`, `Automation.lean`), Christian
  Reitwiessner (`TwoPow.lean`, `Unpair.lean`, `Automation.lean`,
  `CslibFrontier/Foundations/Data/Rat/Approximation.lean`, `EncLen.lean`, `PolyTime.lean`),
  OpenAI and Anton Kovsharov (`BinaryLog.lean`), Vincent Liew (`GrowthDominance.lean`), and
  Matthew Doty, Alexandre Rademaker, and Nick L. Leppelmeier
  (`CslibFrontier/Foundations/Data/Rat/Approximation.lean`).
-/

public section

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

namespace Cslib.PCP

/-! ### Quasipolynomial Feige–Moshkovitz Set Cover reduction -/

/-- Number of parallel-repetition rounds `Ck * (⌈log₂ (⌈log₂ (B + 2)⌉ + 2)⌉ + 1)`. -/
def feigeRounds (Ck B : ℕ) : ℕ :=
  Ck * (Nat.clog 2 (Nat.clog 2 (B + 2) + 2) + 1)

/-- Defining equation for `feigeRounds`. -/
@[simp, scoped grind =]
theorem feigeRounds_eq (Ck B : ℕ) :
    feigeRounds Ck B = Ck * (Nat.clog 2 (Nat.clog 2 (B + 2) + 2) + 1) := by rfl

/-- Partition-system separation target `ℓ(s, k, B)` dominating `explicitThreshold (128^k) (8s) s`
and all logarithmic universe/size slack terms. -/
def feigeTarget (s k B : ℕ) : ℕ :=
  let c₁ := 40000 * s * s
  let c₂ := 2048 * s * (8 * s) * (Nat.clog 2 (7 * k + 2) + 4)
  max (c₁ * c₁ * c₁ * c₁) (c₂ * c₂ * c₂ * c₂) +
    16 * s * (8 * s) * (k * (Nat.clog 2 B + 8 * s * Nat.clog 2 baseRightDeg +
      Nat.clog 2 baseExpanderDeg + 2) + 4)

/-- Defining equation for `feigeTarget`. -/
theorem feigeTarget_eq (s k B : ℕ) :
    feigeTarget s k B =
      let c₁ := 40000 * s * s
      let c₂ := 2048 * s * (8 * s) * (Nat.clog 2 (7 * k + 2) + 4)
      max (c₁ * c₁ * c₁ * c₁) (c₂ * c₂ * c₂ * c₂) +
        16 * s * (8 * s) * (k * (Nat.clog 2 B + 8 * s * Nat.clog 2 baseRightDeg +
          Nat.clog 2 baseExpanderDeg + 2) + 4) := by rfl

/-- Binary exponent `ν(s, Ck, g)` whose unary fuel `2 ^ ν` dominates both `powProjGame` and
`agreementToSetCover`. -/
def feigeFuelExp (s Ck : ℕ)
    (g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool)) : ℕ :=
  let G₀ := regularBaseGame g
  let k := feigeRounds Ck G₀.numRight
  max (feigeTarget s k G₀.numRight)
    (k * (Nat.clog 2 G₀.numRight + Nat.clog 2 baseRightDeg + 15))

/-- Defining equation for `feigeFuelExp`. -/
theorem feigeFuelExp_eq (s Ck : ℕ)
    (g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool)) :
    feigeFuelExp s Ck g =
      let G₀ := regularBaseGame g
      let k := feigeRounds Ck G₀.numRight
      max (feigeTarget s k G₀.numRight)
        (k * (Nat.clog 2 G₀.numRight + Nat.clog 2 baseRightDeg + 15)) := by rfl

/-- Boosted repeated projection game underlying `feigeSetCover s Ck g`: `k`-fold parallel
repetition of `regularBaseGame g` composed with the injective `(8 * s)`-tuple sampler. -/
def feigeBoostGame (s Ck : ℕ)
    (g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool)) : ProjGameInstance :=
  let G₀ := regularBaseGame g
  let k := feigeRounds Ck G₀.numRight
  boostProjGameByTuples (powProjGame G₀ k) (injTuples (baseRightDeg ^ k) (8 * s))

/-- Defining equation for `feigeBoostGame`. -/
theorem feigeBoostGame_eq (s Ck : ℕ)
    (g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool)) :
    feigeBoostGame s Ck g =
      let G₀ := regularBaseGame g
      let k := feigeRounds Ck G₀.numRight
      boostProjGameByTuples (powProjGame G₀ k) (injTuples (baseRightDeg ^ k) (8 * s)) := by rfl

private def feigeSetCoverCapped (s Ck : ℕ)
    (q : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool) × ℕ) :
    Cslib.Complexity.SetCoverInstance :=
  let G₀ := regularBaseGame q.1
  let k := feigeRounds Ck G₀.numRight
  let Gₖ := powProjGameCapped G₀ k q.2
  let Gb := boostProjGameByTuples Gₖ (injTuples (Gₖ.degR 0) (8 * s))
  let p := explicitParams (128 ^ k) (8 * s) s (feigeTarget s k G₀.numRight)
  agreementToSetCoverCapped Gb p q.2

/-- Quasipolynomial Feige–Moshkovitz reduction from `GapTwoCSP` to unweighted Set Cover. -/
def feigeSetCover (s Ck : ℕ)
    (g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool)) :
    Cslib.Complexity.SetCoverInstance :=
  feigeSetCoverCapped s Ck (g, 2 ^ feigeFuelExp s Ck g)

/-- Defining equation for `feigeSetCover`. -/
theorem feigeSetCover_eq (s Ck : ℕ)
    (g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool)) :
    feigeSetCover s Ck g =
      let G₀ := regularBaseGame g
      let k := feigeRounds Ck G₀.numRight
      let M := 2 ^ feigeFuelExp s Ck g
      let Gₖ := powProjGameCapped G₀ k M
      let Gb := boostProjGameByTuples Gₖ (injTuples (Gₖ.degR 0) (8 * s))
      let p := explicitParams (128 ^ k) (8 * s) s (feigeTarget s k G₀.numRight)
      agreementToSetCoverCapped Gb p M := by rfl

/-- Quasipolynomial Feige–Moshkovitz reduction from `GapTwoCSP` to weighted Set Cover (unit
weights). -/
def feigeWeightedSetCover (s Ck : ℕ)
    (g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool)) :
    Cslib.Complexity.WeightedSetCoverInstance :=
  ⟨(feigeSetCover s Ck g).system.toWeighted, (feigeSetCover s Ck g).budget⟩

/-- Defining equation for `feigeWeightedSetCover`. -/
@[simp, scoped grind =]
theorem feigeWeightedSetCover_eq (s Ck : ℕ)
    (g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool)) :
    feigeWeightedSetCover s Ck g =
      ⟨(feigeSetCover s Ck g).system.toWeighted, (feigeSetCover s Ck g).budget⟩ := by rfl

private theorem explicitThreshold_le_feigeTarget (s k B : ℕ) :
    explicitThreshold (128 ^ k) (8 * s) s ≤ feigeTarget s k B := by
  rw [explicitThreshold_eq, feigeTarget,
    show (128 : ℕ) ^ k = 2 ^ (7 * k) by rw [show (128 : ℕ) = 2 ^ 7 by decide, ← pow_mul],
    Nat.clog_pow 2 (7 * k) (by decide)]
  exact Nat.le_add_right _ _

private theorem real_log_le_of_le_two_pow {a e : ℕ} (ha : 0 < a) (h : a ≤ 2 ^ e) :
    Real.log (a : ℝ) ≤ (e : ℝ) := by
  have h1 := Real.log_le_log (Nat.cast_pos.2 ha) (by exact_mod_cast h : (a : ℝ) ≤ (2 : ℝ) ^ e)
  rw [Real.log_pow] at h1
  exact h1.trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]))

private theorem feige_deg_le_pow {s Ck B : ℕ} (hCk : 8 * s ≤ Ck) :
    8 * s ≤ baseRightDeg ^ feigeRounds Ck B := by
  have hk : 8 * s ≤ feigeRounds Ck B :=
    le_trans hCk (Nat.le_mul_of_pos_right Ck (Nat.succ_pos _))
  exact le_trans Nat.lt_two_pow_self.le
    ((Nat.pow_le_pow_left (by have := four_le_baseRightDeg; omega : 2 ≤ baseRightDeg) _).trans
      (Nat.pow_le_pow_right (by have := four_le_baseRightDeg; omega) hk))


private theorem feigeSetCover_eq_agreement {s Ck : ℕ} (hs : 2 ≤ s)
    (g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool)) :
    let G₀ := regularBaseGame g
    let k := feigeRounds Ck G₀.numRight
    let p := explicitParams (128 ^ k) (8 * s) s (feigeTarget s k G₀.numRight)
    feigeSetCover s Ck g =
      agreementToSetCover (feigeBoostGame s Ck g)
        (explicitPartitionSystem p (by
          dsimp only [p, explicitParams]
          omega)) := by
  set G₀ := regularBaseGame g
  set B₀ := G₀.numRight
  set k := feigeRounds Ck B₀
  set ℓ := feigeTarget s k B₀
  set M := 2 ^ feigeFuelExp s Ck g
  obtain ⟨hWF₀, hS₀, hBi₀, hB2, hL0, hA0, hR0, -⟩ := regularBaseGame_spec g
  have hR4 : 4 ≤ baseRightDeg := four_le_baseRightDeg
  have hE0 : G₀.edges.length = baseRightDeg * B₀ := by
    have := (G₀.biRegular_card_edges hWF₀ hBi₀).2
    linarith
  have hmax_le : max (max G₀.numLeft G₀.numRight)
      (max (max G₀.leftAlphabet G₀.rightAlphabet) G₀.edges.length) ≤
      2 ^ (Nat.clog 2 B₀ + Nat.clog 2 baseRightDeg + 15) := by
    have h1b : 1 ≤ baseRightDeg * B₀ := Nat.mul_pos (by omega) (lt_of_lt_of_le (by decide) hB2)
    have hprod : baseRightDeg * B₀ * 2 ^ 14 ≤
        2 ^ (Nat.clog 2 B₀ + Nat.clog 2 baseRightDeg + 15) := by
      rw [pow_add, pow_add, mul_comm (2 ^ Nat.clog 2 B₀)]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _)
        (Nat.le_pow_clog (by decide) _)) (Nat.pow_le_pow_right (by decide) (by decide))
    refine (max_le (max_le ?_ ((Nat.le_mul_of_pos_left B₀ (by omega)).trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos 14)))) (max_le (max_le
      (hA0 ▸ (show 128 * 128 = 2 ^ 14 by decide).le.trans (Nat.le_mul_of_pos_left _ h1b))
      (hR0 ▸ (show 128 ≤ 2 ^ 14 by decide).trans (Nat.le_mul_of_pos_left _ h1b)))
      (hE0.le.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos 14))))).trans hprod
    rw [hL0]
    have hle : baseExpanderDeg ≤ baseRightDeg := by
      rw [baseRightDeg_eq]
      omega
    exact (Nat.mul_le_mul_right B₀ hle).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos 14))
  have hGcap : powProjGameCapped G₀ k M = powProjGame G₀ k :=
    powProjGameCapped_eq hWF₀ ((Nat.pow_le_pow_left hmax_le k).trans <| by
      rw [← pow_mul, mul_comm]
      exact Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have hdeg0 : (powProjGame G₀ k).degR 0 = baseRightDeg ^ k :=
    (powProjGame_spec hWF₀ hS₀ hBi₀ k).2.2.1.2 0
      (powProjGame_numRight G₀ k ▸ Nat.pow_pos (lt_of_lt_of_le (by decide) hB2))
  set p := explicitParams (128 ^ k) (8 * s) s ℓ
  have hpD : 2 ≤ p.numParts := by
    dsimp only [p, explicitParams]
    omega
  obtain ⟨-, -, hlogU, hW, hu1⟩ := explicitPartitionSystem_asymptotic (L := 128 ^ k) (D := 8 * s)
    (s := s) (ℓ := ℓ) (by omega) le_rfl (explicitThreshold_le_feigeTarget s k B₀)
  have huM : explicitSize p ≤ M := by
    have hlog : Real.log (explicitSize p : ℝ) ≤ Real.log ((2 ^ ℓ : ℕ) : ℝ) := by
      have hs0 : (0 : ℝ) < s := by positivity
      have hcoef : (1 : ℝ) ≤ (1 - 1 / (s : ℝ)) * ((8 * s : ℕ) : ℝ) * Real.log 2 := by
        rw [show (1 - 1 / (s : ℝ)) * ((8 * s : ℕ) : ℝ) = 8 * (s : ℝ) - 8 by
          push_cast
          field_simp]
        cast_nlinarith only [hs, Cslib.ForMathlib.Real.half_le_log_two]
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      nlinarith only [hcoef, mul_le_mul_of_nonneg_right hlogU
          (by linarith only [Cslib.ForMathlib.Real.half_le_log_two] : 0 ≤ Real.log 2),
        Real.log_nonneg (Nat.one_le_cast.2 (explicitSize_pos (p := p) hpD))]
    exact (Nat.cast_le.1 ((Real.log_le_log_iff (Nat.cast_pos.2 (explicitSize_pos (p := p) hpD))
      (by positivity)).1 hlog)).trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  dsimp only [feigeSetCover, feigeSetCoverCapped]
  rw [hGcap, hdeg0, ← feigeBoostGame_eq]
  exact agreementToSetCoverCapped_eq _ hpD (hW.trans huM) (hu1.trans huM) huM


/-- Structural and dimension bounds for `feigeBoostGame s Ck g`. -/
theorem feigeBoostGame_spec {s Ck : ℕ} (hs : 1 ≤ s) (hCk : 8 * s ≤ Ck)
    (g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool)) :
    let B₀ := (regularBaseGame g).numRight
    let k := feigeRounds Ck B₀
    let Gb := feigeBoostGame s Ck g
    Gb.WellFormed ∧ Gb.IsSimple ∧
      Gb.IsBiRegular (2 ^ k * (8 * s * Nat.descFactorial (baseRightDeg ^ k - 1) (8 * s - 1)))
        (8 * s) ∧
      Gb.rightAlphabet = 128 ^ k ∧ 0 < Gb.numLeft ∧ 0 < Gb.numRight ∧
      0 < 2 ^ k * (8 * s * Nat.descFactorial (baseRightDeg ^ k - 1) (8 * s - 1)) ∧
      Gb.numLeft ≤ 2 ^ (k * (Nat.clog 2 baseExpanderDeg + Nat.clog 2 B₀)) ∧
      Gb.numRight ≤ 2 ^ (k * (Nat.clog 2 B₀ + 8 * s * Nat.clog 2 baseRightDeg)) := by
  set G₀ := regularBaseGame g
  set B₀ := G₀.numRight
  set k := feigeRounds Ck B₀
  set Gₖ := powProjGame G₀ k
  set H := injectiveTupleSampler (baseRightDeg ^ k) (8 * s) (feige_deg_le_pow hCk)
  have hGb : feigeBoostGame s Ck g = boostProjGame Gₖ H := by
    rw [feigeBoostGame_eq, boostProjGame_eq, injectiveTupleSampler_tuples]
  obtain ⟨hWF₀, hS₀, hBi₀, hB2, hL0, -, hR0, -⟩ := regularBaseGame_spec g
  obtain ⟨hWFk, hSk, hBik, -⟩ := powProjGame_spec hWF₀ hS₀ hBi₀ k
  have hB2' : 2 ≤ B₀ := hB2
  have hdL_pos : 0 < 2 ^ k * (8 * s * Nat.descFactorial (baseRightDeg ^ k - 1) (8 * s - 1)) :=
    Nat.mul_pos (Nat.two_pow_pos k) (Nat.mul_pos (by omega)
      (Nat.descFactorial_pos.2 (Nat.sub_le_sub_right (feige_deg_le_pow (B := B₀) hCk) 1)))
  refine ⟨hGb ▸ boostProjGame_wellFormed hWFk hBik.2 H,
    hGb ▸ boostProjGame_isSimple hBik.2 hSk H,
    hGb ▸ injectiveTupleSampler_leftDeg (baseRightDeg ^ k) (8 * s)
      (feige_deg_le_pow hCk) ▸ boostProjGame_isBiRegular hWFk hBik H,
    by rw [feigeBoostGame_eq, boostProjGameByTuples_rightAlphabet, powProjGame_rightAlphabet, hR0],
    ?_, ?_, hdL_pos, ?_, ?_⟩
  · rw [feigeBoostGame_eq, boostProjGameByTuples_numLeft, powProjGame_numLeft, hL0]
    have hE2 := two_le_baseExpanderDeg
    exact Nat.pow_pos (Nat.mul_pos (by omega) (by omega))
  · rw [hGb, boostProjGame_eq, boostProjGameByTuples_numRight, powProjGame_numRight]
    exact Nat.mul_pos (Nat.pow_pos (by omega)) H.tuples_nonempty
  · rw [feigeBoostGame_eq, boostProjGameByTuples_numLeft, powProjGame_numLeft, hL0]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_pow_clog (b := 2) (by decide) _)
      (Nat.le_pow_clog (b := 2) (by decide) _)) k).trans_eq (by rw [← pow_add, ← pow_mul, mul_comm])
  · rw [feigeBoostGame_eq, boostProjGameByTuples_numRight, powProjGame_numRight, length_injTuples]
    calc B₀ ^ k * Nat.descFactorial (baseRightDeg ^ k) (8 * s)
        ≤ B₀ ^ k * (baseRightDeg ^ k) ^ (8 * s) :=
          Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
      _ = (B₀ * baseRightDeg ^ (8 * s)) ^ k := by
          rw [← pow_mul, mul_comm k (8 * s), pow_mul, ← mul_pow]
      _ ≤ (2 ^ Nat.clog 2 B₀ * (2 ^ Nat.clog 2 baseRightDeg) ^ (8 * s)) ^ k :=
          Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _)
            (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)) k
      _ = 2 ^ (k * (Nat.clog 2 B₀ + 8 * s * Nat.clog 2 baseRightDeg)) := by
          rw [← pow_mul, mul_comm (Nat.clog 2 baseRightDeg) (8 * s), ← pow_add, ← pow_mul, mul_comm]


/-- Completeness of `feigeSetCover`: every satisfiable `GapTwoCSP` instance maps to a yes-instance
of `GapSetCoverFn r` for any ratio function `r`. -/
theorem feigeSetCover_complete {s Ck : ℕ} (hs : 2 ≤ s) (hCk : 8 * s ≤ Ck)
    {g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool)}
    (hsat : (g.toGraph id).Satisfiable) (r : Cslib.Complexity.SetSystem → ℝ) :
    feigeSetCover s Ck g ∈ (Cslib.Complexity.GapSetCoverFn r).yes := by
  rw [feigeSetCover_eq_agreement hs g, Cslib.Complexity.mem_yes_GapSetCoverFn,
    agreementToSetCover_budget]
  obtain ⟨hWF₀, hS₀, hBi₀, -, -, -, -, -⟩ := regularBaseGame_spec g
  obtain ⟨hWFb, -, hBib, hRb, -, -, -, -, -⟩ := feigeBoostGame_spec (by omega) hCk g
  set G₀ := regularBaseGame g
  set k := feigeRounds Ck G₀.numRight
  obtain ⟨-, -, hBik, -⟩ := powProjGame_spec hWF₀ hS₀ hBi₀ k
  set H := injectiveTupleSampler (baseRightDeg ^ k) (8 * s) (feige_deg_le_pow hCk)
  have hsat_b : (feigeBoostGame s Ck g).Satisfiable := by
    rw [feigeBoostGame_eq]
    dsimp only
    rw [← injectiveTupleSampler_tuples _ _ (feige_deg_le_pow hCk), ← boostProjGame_eq]
    exact boostProjGame_satisfiable hBik.2 H
      (powProjGame_satisfiable hWF₀ (regularBaseGame_satisfiable hsat) k)
  exact agreementToSetCover_complete hWFb hBib.2
    (by simp only [explicitPartitionSystem_numParts, explicitParams])
    (by simp only [explicitPartitionSystem_numPartitions, explicitParams, hRb]) hsat_b


private theorem feigeTarget_le_poly {s Ck B : ℕ} :
    let D := 8 * s
    let K0 := (40000 * s * s) ^ 4 + (2048 * s * D * 13) ^ 4 +
      16 * s * D * (D * Nat.clog 2 baseRightDeg + Nat.clog 2 baseExpanderDeg + 7)
    let m := Nat.clog 2 (Nat.clog 2 (B + 2) + 2) + 1
    feigeTarget s (Ck * m) B ≤ K0 * (Ck + 1) ^ 4 * 2 ^ (4 * m) := by
  intro D K0 m
  set P := (Ck + 1) ^ 4 * 2 ^ (4 * m)
  set C0 := D * Nat.clog 2 baseRightDeg + Nat.clog 2 baseExpanderDeg + 2
  have hP1 : 1 ≤ P := Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.two_pow_pos _)
  have hc2_le : (2048 * s * D * (Nat.clog 2 (7 * (Ck * m) + 2) + 4)) ^ 4 ≤
      (2048 * s * D * 13) ^ 4 * P := by
    have hcl : Nat.clog 2 (7 * (Ck * m) + 2) + 4 ≤ 13 * ((Ck + 1) * 2 ^ m) := by
      have := Nat.clog_le_of_le_pow (b := 2) (Nat.lt_two_pow_self (n := 7 * (Ck * m) + 2)).le
      nlinarith [Nat.mul_le_mul (Nat.le_succ Ck) (Nat.lt_two_pow_self (n := m)).le,
        Nat.mul_pos (Nat.succ_pos Ck) (Nat.two_pow_pos m)]
    refine (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hcl) 4).trans_eq ?_
    simp only [P, mul_pow, ← pow_mul, mul_comm m 4]
    ring
  have htail : 16 * s * D * (Ck * m * (Nat.clog 2 B + C0) + 4) ≤ 16 * s * D * (C0 + 5) * P := by
    have hclogB : Nat.clog 2 B ≤ 2 ^ m :=
      (Nat.clog_mono_right 2 (by omega : B ≤ B + 2)).trans <| (Nat.le_add_right _ 2).trans <|
        (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    have h1 := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.le_succ Ck) (Nat.lt_two_pow_self (n := m)).le)
      (by nlinarith only [hclogB, Nat.le_mul_of_pos_right C0 (Nat.two_pow_pos m)] :
        Nat.clog 2 B + C0 ≤ (C0 + 1) * 2 ^ m)
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left (C0 + 1)
      (Nat.le_self_pow (by decide : 4 ≠ 0) (Ck + 1)))
      ((pow_add 2 m m).symm.le.trans (Nat.pow_le_pow_right (by decide) (by omega : m + m ≤ 4 * m)))
    have h3 : Ck * m * (Nat.clog 2 B + C0) + 4 ≤ (C0 + 5) * P := by
      dsimp only [P] at hP1 ⊢
      nlinarith only [h1, h2, hP1]
    exact (Nat.mul_le_mul_left _ h3).trans_eq (by ring)
  have h4 (x : ℕ) : x * x * x * x = x ^ 4 := by ring
  dsimp only [feigeTarget]
  rw [h4, h4, show Nat.clog 2 B + D * Nat.clog 2 baseRightDeg + Nat.clog 2 baseExpanderDeg + 2 =
    Nat.clog 2 B + C0 by omega]
  exact (Nat.add_le_add (max_le
    ((Nat.le_mul_of_pos_right _ hP1).trans (Nat.mul_le_mul_right P (Nat.le_add_right _ _)))
    (hc2_le.trans (Nat.mul_le_mul_right P (Nat.le_add_left _ _)))) htail).trans_eq (by ring)

private theorem exists_feigeCk {α : ℝ} (hα0 : 0 < α) (s : ℕ) :
    ∃ Ck : ℕ, 8 * s ≤ Ck ∧ ∀ B : ℕ,
      128 * ((8 * s : ℕ) : ℝ) ^ 2 * (feigeTarget s (feigeRounds Ck B) B : ℝ) ^ 4 / α ^ 2 ≤
        Real.exp (baseGap ^ 2 * (feigeRounds Ck B : ℝ) / 3200) := by
  set D := 8 * s
  set K0 : ℕ := (40000 * s * s) ^ 4 + (2048 * s * D * 13) ^ 4 +
    16 * s * D * (D * Nat.clog 2 baseRightDeg + Nat.clog 2 baseExpanderDeg + 7)
  set K1 : ℝ := 128 * (D : ℝ) ^ 2 * (K0 : ℝ) ^ 4 / α ^ 2
  set u : ℝ := baseGap ^ 2 / 6400
  have hu : 0 < u := div_pos (sq_pos_of_pos baseGap_bounds.1) (by norm_num)
  set Ck : ℕ := max (8 * s) (Nat.ceil (32 / u) +
    Nat.ceil (K1 * (2 : ℝ) ^ 16 * (Nat.factorial 17 : ℝ) / u ^ 17) + 1)
  refine ⟨Ck, le_max_left _ _, fun B => ?_⟩
  set m := Nat.clog 2 (Nat.clog 2 (B + 2) + 2) + 1
  have hCk1 : 1 ≤ Ck := le_trans (Nat.le_add_left 1 _) (le_max_right _ _)
  have hlhs : 128 * (D : ℝ) ^ 2 * (feigeTarget s (Ck * m) B : ℝ) ^ 4 / α ^ 2 ≤
      K1 * ((Ck : ℝ) + 1) ^ 16 * (2 : ℝ) ^ (16 * m) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast feigeTarget_le_poly (s := s) (Ck := Ck) (B := B) :
        (feigeTarget s (Ck * m) B : ℝ) ≤ (K0 : ℝ) * ((Ck : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (4 * m)) 4)
      (by positivity)) (by positivity)).trans_eq <| by
      simp only [K1, mul_pow, ← pow_mul]
      ring
  have h2exp : (2 : ℝ) ^ (16 * m) ≤ Real.exp (16 * (m : ℝ)) :=
    (pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1) _).trans_eq
      (by rw [← Real.exp_natCast_mul, mul_one, Nat.cast_mul, Nat.cast_ofNat])
  have hCk_u : (32 : ℝ) ≤ u * (Ck : ℝ) := mul_comm (Ck : ℝ) u ▸ (div_le_iff₀ hu).1
    ((Nat.le_ceil _).trans (Nat.cast_le.2 (by omega)))
  have hCk_K1 : K1 * ((Ck : ℝ) + 1) ^ 16 ≤ Real.exp (u * (Ck : ℝ)) := by
    have h1 : K1 * (2 : ℝ) ^ 16 * (Nat.factorial 17 : ℝ) ≤ (Ck : ℝ) * u ^ 17 :=
      (div_le_iff₀ (pow_pos hu 17)).1 ((Nat.le_ceil _).trans (Nat.cast_le.2 (by omega)))
    have hadd : ((Ck : ℝ) + 1) ^ 16 ≤ (2 : ℝ) ^ 16 * (Ck : ℝ) ^ 16 :=
      (pow_le_pow_left₀ (by positivity) (by cast_linarith) 16).trans_eq (mul_pow _ _ _)
    refine ((mul_le_mul_of_nonneg_left hadd (by positivity)).trans ?_).trans
      (Real.pow_div_factorial_le_exp (u * (Ck : ℝ)) (by positivity) 17)
    rw [le_div_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos 17)), mul_pow, pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (Ck : ℝ) ^ 16)]
  have hexp_split : Real.exp (u * (Ck : ℝ)) * Real.exp (16 * (m : ℝ)) ≤
      Real.exp (baseGap ^ 2 * ((Ck * m : ℕ) : ℝ) / 3200) := by
    have hrew : baseGap ^ 2 * ((Ck * m : ℕ) : ℝ) / 3200 = 2 * (u * (Ck : ℝ) * (m : ℝ)) := by
      simp only [u, Nat.cast_mul]
      ring
    rw [← Real.exp_add, hrew]
    exact Real.exp_le_exp.2 (by
      cast_nlinarith only [(show 1 ≤ m from Nat.succ_pos _), hCk_u,
        show 0 ≤ u * (Ck : ℝ) by positivity])
  exact hlhs.trans ((mul_le_mul hCk_K1 h2exp (by positivity) (by positivity)).trans hexp_split)

private theorem feigeTarget_ge_c1 (s k B : ℕ) : (40000 * s * s) ^ 4 ≤ feigeTarget s k B := by
  have hth := explicitThreshold_le_feigeTarget s k B
  rw [explicitThreshold_eq] at hth
  exact (show (40000 * s * s) ^ 4 =
    40000 * s * s * (40000 * s * s) * (40000 * s * s) * (40000 * s * s) by ring).le.trans
    ((le_max_left _ _).trans hth)

/-- Universe-size logarithm bounds for `feigeSetCover s Ck g`: its ground-set size `N`
satisfies `8 * s ≤ ln N ≤ (1 + 3 / s) * (ℓ / (8 * s))`, where
`ℓ = feigeTarget s (feigeRounds Ck (regularBaseGame g).numRight) (regularBaseGame g).numRight`. -/
theorem feigeSetCover_log_range {s Ck : ℕ} (hs : 2 ≤ s) (hCk : 8 * s ≤ Ck)
    (g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool)) :
    let S := feigeSetCover s Ck g
    let B₀ := (regularBaseGame g).numRight
    let ℓ := feigeTarget s (feigeRounds Ck B₀) B₀
    8 * (s : ℝ) ≤ Real.log (S.system.ground.length : ℝ) ∧
      Real.log (S.system.ground.length : ℝ) ≤
        (1 + 3 / (s : ℝ)) * ((ℓ : ℝ) / ((8 * s : ℕ) : ℝ)) := by
  dsimp only
  rw [feigeSetCover_eq_agreement hs g, agreementToSetCover_ground, List.length_range]
  set B₀ := (regularBaseGame g).numRight
  set D := 8 * s
  set k := feigeRounds Ck B₀
  set ℓ := feigeTarget s k B₀
  set Gb := feigeBoostGame s Ck g
  set p := explicitParams (128 ^ k) D s ℓ
  have hpD : 2 ≤ p.numParts := by
    dsimp only [p, explicitParams]
    omega
  set u := (explicitPartitionSystem p hpD).size
  obtain ⟨-, -, -, -, -, hBR_pos, -, -, hBR_le⟩ := feigeBoostGame_spec (by omega) hCk g
  obtain ⟨-, hlogL, hlogU, -, -⟩ := explicitPartitionSystem_asymptotic (L := 128 ^ k) (D := D)
    (s := s) (ℓ := ℓ) (by omega) le_rfl (explicitThreshold_le_feigeTarget s k B₀)
  have hu_pos : 0 < u := by
    rw [show u = explicitSize p from explicitPartitionSystem_size p hpD]
    exact explicitSize_pos (p := p) hpD
  rw [← explicitPartitionSystem_size p hpD] at hlogL hlogU
  have hlogBR : Real.log (Gb.numRight : ℝ) ≤ (ℓ : ℝ) / (16 * (s : ℝ) * (D : ℝ)) := by
    have hnat : 16 * s * D * (k * (Nat.clog 2 B₀ + D * Nat.clog 2 baseRightDeg)) ≤ ℓ := by
      dsimp only [ℓ, feigeTarget]
      exact le_trans (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left k (by
        dsimp only [D]
        omega)).trans (Nat.le_add_right _ 4))) (Nat.le_add_left _ _)
    have h1 : Real.log (Gb.numRight : ℝ) ≤
        ((k * (Nat.clog 2 B₀ + D * Nat.clog 2 baseRightDeg) : ℕ) : ℝ) :=
      real_log_le_of_le_two_pow hBR_pos hBR_le
    rw [le_div_iff₀ (by positivity)]
    cast_nlinarith only [h1, hnat, show (0 : ℝ) ≤ 16 * (s : ℝ) * (D : ℝ) by positivity]
  have hlogU_le : Real.log (u : ℝ) ≤ (1 + 2 / (s : ℝ)) * ((ℓ : ℝ) / (D : ℝ)) := by
    have hs0 : (0 : ℝ) < s := by positivity
    have hinv : (1 : ℝ) ≤ (1 - 1 / (s : ℝ)) * (1 + 2 / (s : ℝ)) := by
      field_simp
      cast_nlinarith only [hs]
    nlinarith only [hinv, Real.log_nonneg (Nat.one_le_cast.2 hu_pos),
      mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).2 (by linarith only [hlogU]) :
        (1 - 1 / (s : ℝ)) * Real.log (u : ℝ) ≤ (ℓ : ℝ) / (D : ℝ))
        (by positivity : (0 : ℝ) ≤ 1 + 2 / (s : ℝ))]
  rw [Nat.cast_mul Gb.numRight u, Real.log_mul (by positivity) (by positivity)]
  refine ⟨?_, ?_⟩
  · have h8D : 8 * s * D ≤ 40000 * s * s := by
      dsimp only [D]
      nlinarith only [hs]
    have hℓ_ge : 8 * s * D ≤ ℓ :=
      (h8D.trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)).trans (feigeTarget_ge_c1 s k B₀)
    linarith only [(le_div_iff₀ (by positivity : (0 : ℝ) < D)).2
        (by exact_mod_cast hℓ_ge : 8 * (s : ℝ) * D ≤ ℓ),
      hlogL, Real.log_nonneg (Nat.one_le_cast.2 hBR_pos)]
  · have h16 : (ℓ : ℝ) / (16 * (s : ℝ) * (D : ℝ)) ≤ (1 / (s : ℝ)) * ((ℓ : ℝ) / (D : ℝ)) := by
      rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [show (0 : ℝ) ≤ (ℓ : ℝ) * (s : ℝ) * (D : ℝ) by positivity]
    linarith only [hlogBR, hlogU_le, h16, show (1 / (s : ℝ)) * ((ℓ : ℝ) / (D : ℝ)) +
      (1 + 2 / (s : ℝ)) * ((ℓ : ℝ) / (D : ℝ)) = (1 + 3 / (s : ℝ)) * ((ℓ : ℝ) / (D : ℝ)) by ring]

/-- Budget dominance for `feigeSetCover s Ck g`: `ln N * budget ≤ N`, where `N` is the ground-set
size of `feigeSetCover s Ck g`. -/
theorem feigeSetCover_log_mul_budget_le {s Ck : ℕ} (hs : 2 ≤ s) (hCk : 8 * s ≤ Ck)
    (g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool)) :
    let S := feigeSetCover s Ck g
    Real.log (S.system.ground.length : ℝ) * (S.budget : ℝ) ≤ (S.system.ground.length : ℝ) := by
  dsimp only
  have hlogN_le := (feigeSetCover_log_range hs hCk g).2
  rw [feigeSetCover_eq_agreement hs g, agreementToSetCover_ground, List.length_range] at hlogN_le ⊢
  rw [agreementToSetCover_budget]
  set B₀ := (regularBaseGame g).numRight
  set D := 8 * s
  set k := feigeRounds Ck B₀
  set ℓ := feigeTarget s k B₀
  set Gb := feigeBoostGame s Ck g
  set p := explicitParams (128 ^ k) D s ℓ
  have hpD : 2 ≤ p.numParts := by
    dsimp only [p, explicitParams]
    omega
  set u := (explicitPartitionSystem p hpD).size
  obtain ⟨-, -, -, -, hAL_pos, hBR_pos, -, hAL_le, -⟩ := feigeBoostGame_spec (by omega) hCk g
  obtain ⟨-, hlogL, -, -, -⟩ := explicitPartitionSystem_asymptotic (L := 128 ^ k) (D := D)
    (s := s) (ℓ := ℓ) (by omega) le_rfl (explicitThreshold_le_feigeTarget s k B₀)
  rw [← explicitPartitionSystem_size p hpD] at hlogL
  have hℓ_ge_c1 : (40000 * s * s) ^ 4 ≤ ℓ := feigeTarget_ge_c1 s k B₀
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le (Nat.pow_pos (by positivity)) hℓ_ge_c1
  have hu_pos : 0 < u := by
    rw [show u = explicitSize p from explicitPartitionSystem_size p hpD]
    exact explicitSize_pos (p := p) hpD
  have hlog_ℓ : Real.log (ℓ : ℝ) ≤ (ℓ : ℝ) / (2 * (D : ℝ)) := by
    have h4D : 4 * D ≤ 40000 * s * s := by
      dsimp only [D]
      nlinarith only [hs]
    have hsq : (4 * (D : ℝ)) ^ 2 ≤ (ℓ : ℝ) := by
      exact_mod_cast ((Nat.pow_le_pow_left h4D 2).trans
        (Nat.pow_le_pow_right (by positivity) (by decide))).trans hℓ_ge_c1
    have h2 : Real.log (ℓ : ℝ) = 2 * Real.log (Real.sqrt (ℓ : ℝ)) := by
      rw [← Real.sq_sqrt (Nat.cast_nonneg ℓ), Real.log_pow]
      norm_num
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [h2, Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 hℓ_pos)),
      Real.le_sqrt_of_sq_le hsq, Real.mul_self_sqrt (Nat.cast_nonneg ℓ),
      Real.sqrt_nonneg (ℓ : ℝ), show (0 : ℝ) ≤ D by positivity]
  have hlogAL : Real.log (Gb.numLeft : ℝ) ≤ (ℓ : ℝ) / (2 * (D : ℝ)) := by
    have h2D : 2 * D ≤ 16 * s * D := by
      dsimp only [D]
      nlinarith only [hs]
    have hnat : 2 * D * (k * (Nat.clog 2 baseExpanderDeg + Nat.clog 2 B₀)) ≤ ℓ := by
      dsimp only [ℓ, feigeTarget]
      exact le_trans (Nat.mul_le_mul h2D ((Nat.mul_le_mul_left k (by omega)).trans
        (Nat.le_add_right _ 4))) (Nat.le_add_left _ _)
    rw [le_div_iff₀ (by positivity)]
    cast_nlinarith only [real_log_le_of_le_two_pow hAL_pos hAL_le, hnat,
      show (0 : ℝ) ≤ 2 * (D : ℝ) by positivity]
  have hlogN_ℓ : Real.log ((Gb.numRight * u : ℕ) : ℝ) ≤ (ℓ : ℝ) := hlogN_le.trans <| by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have h3s : 3 / (s : ℝ) ≤ 3 := (div_le_iff₀ (by positivity)).2 (by cast_linarith only [hs])
    cast_nlinarith only [h3s, show 16 ≤ 8 * s by omega, Nat.cast_nonneg (α := ℝ) ℓ]
  have hprod_u : (ℓ : ℝ) * (Gb.numLeft : ℝ) ≤ (u : ℝ) :=
    (Real.log_le_log_iff (by positivity) (by positivity)).1 <| by
      rw [Real.log_mul (by positivity) (by positivity)]
      linarith only [hlog_ℓ, hlogAL, hlogL,
        show (ℓ : ℝ) / (2 * (D : ℝ)) + (ℓ : ℝ) / (2 * (D : ℝ)) = (ℓ : ℝ) / (D : ℝ) by ring]
  exact ((mul_le_mul_of_nonneg_right hlogN_ℓ (Nat.cast_nonneg _)).trans hprod_u).trans (by
    rw [Nat.cast_mul]
    exact le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 hBR_pos))

/-- Soundness of `feigeSetCover`. -/
theorem feigeSetCover_sound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {s Ck : ℕ}
    (hsα : 8 / α ≤ (s : ℝ)) (hs1α : 4 / (1 - α) ≤ (s : ℝ)) (hCk : 8 * s ≤ Ck)
    {g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool)}
    (hunsat : 1 / (2 : ℝ) ^ 61 ≤ (g.toGraph id).unsatVal)
    (hgap : 128 * ((8 * s : ℕ) : ℝ) ^ 2 *
        (feigeTarget s (feigeRounds Ck (regularBaseGame g).numRight)
          (regularBaseGame g).numRight : ℝ) ^ 4 / α ^ 2 ≤
      Real.exp (baseGap ^ 2 * (feigeRounds Ck (regularBaseGame g).numRight : ℝ) / 3200)) :
    feigeSetCover s Ck g ∈
      (Cslib.Complexity.GapSetCoverFn fun S => (1 - α) * Real.log (S.ground.length : ℝ)).no := by
  have hs : 2 ≤ s :=
    by exact_mod_cast (by nlinarith only [(div_le_iff₀ hα0).1 hsα, hα0, hα1] : (2 : ℝ) ≤ s)
  obtain ⟨hlogN_ge, hlogN_le⟩ := feigeSetCover_log_range hs hCk g
  have hlogN_dom := feigeSetCover_log_mul_budget_le hs hCk g
  simp only [feigeSetCover_eq_agreement hs g, agreementToSetCover_ground, List.length_range,
    agreementToSetCover_budget] at hlogN_ge hlogN_le hlogN_dom ⊢
  set B₀ := (regularBaseGame g).numRight
  set D := 8 * s
  set k := feigeRounds Ck B₀
  set ℓ := feigeTarget s k B₀
  set Gb := feigeBoostGame s Ck g
  set P := explicitPartitionSystem (explicitParams (128 ^ k) D s ℓ) (show 2 ≤ D by omega)
  obtain ⟨hWF₀, hS₀, hBi₀, -, -, -, -, -⟩ := regularBaseGame_spec g
  obtain ⟨hWFk, -, hBik, -⟩ := powProjGame_spec hWF₀ hS₀ hBi₀ k
  obtain ⟨hWFb, hSb, hBib, hRb, hAL_pos, -, hdL_pos, -, -⟩ := feigeBoostGame_spec (by omega) hCk g
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le (Nat.pow_pos (by positivity)) (feigeTarget_ge_c1 s k B₀)
  set ε_agr : ℝ := α / (8 * (D : ℝ) ^ 2 * (ℓ : ℝ) ^ 2)
  have hAgr := boostProjGame_agreementSoundness hWFk hBik.2
    (Nat.one_le_pow k _ (le_trans (by decide) four_le_baseRightDeg))
    (injectiveTupleSampler (baseRightDeg ^ k) D (feige_deg_le_pow hCk))
    (powProjGame_valueLe hWF₀ baseGap_bounds.1.le (regularBaseGame_valueLe hunsat) k)
    (by positivity : 0 < ε_agr)
  rw [boostProjGame_eq, injectiveTupleSampler_tuples, ← feigeBoostGame_eq] at hAgr
  obtain ⟨hSep, -, -, -, -⟩ := explicitPartitionSystem_asymptotic (L := 128 ^ k) (D := D)
    (s := s) (ℓ := ℓ) (by omega) le_rfl (explicitThreshold_le_feigeTarget s k B₀)
  have hδ_le : (ℓ : ℝ) ^ 2 * (Real.exp (-(baseGap ^ 2 * (k : ℝ) / 3200)) / ε_agr +
      ε_agr * (D : ℝ) * ((D - 1 : ℕ) : ℝ) / 2) ≤ α / 8 := by
    rw [mul_add]
    refine (add_le_add (?_ : _ ≤ α / 16) (?_ : _ ≤ α / 16)).trans_eq (by ring)
    · rw [Real.exp_neg, show (ℓ : ℝ) ^ 2 * ((Real.exp (baseGap ^ 2 * (k : ℝ) / 3200))⁻¹ / ε_agr) =
          8 * (D : ℝ) ^ 2 * (ℓ : ℝ) ^ 4 / (α * Real.exp (baseGap ^ 2 * (k : ℝ) / 3200)) by
        dsimp only [ε_agr]
        field_simp, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [(div_le_iff₀ (by positivity : (0 : ℝ) < α ^ 2)).1 hgap]
    · have hrew : (ℓ : ℝ) ^ 2 * (ε_agr * (D : ℝ) * (D : ℝ) / 2) = α / 16 := by
        dsimp only [ε_agr]
        field_simp [show (D : ℝ) ≠ 0 by positivity]
        ring
      nlinarith only [hrew, mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.sub_le D 1 : ((D - 1 : ℕ) : ℝ) ≤ D)
        (by positivity : (0 : ℝ) ≤ (ℓ : ℝ) ^ 2 * ε_agr * (D : ℝ) / 2)]
  have hratio : (1 - α) * Real.log ((Gb.numRight * P.size : ℕ) : ℝ) ≤
      (1 - (ℓ : ℝ) ^ 2 * (Real.exp (-(baseGap ^ 2 * (k : ℝ) / 3200)) / ε_agr +
        ε_agr * (D : ℝ) * ((D - 1 : ℕ) : ℝ) / 2)) * (((ℓ + 1 : ℕ) : ℝ) / (D : ℝ)) :=
    (((mul_le_mul_of_nonneg_left hlogN_le (by linarith only [hα1])).trans_eq
      (mul_assoc _ _ _).symm).trans (mul_le_mul_of_nonneg_right
        (by nlinarith only [hα0, hα1, ((div_le_div_iff₀ (by positivity) (by norm_num)).2
          (by linarith only [(div_le_iff₀ hα0).1 hsα] : 3 * 8 ≤ 3 * α * (s : ℝ)) :
            3 / (s : ℝ) ≤ 3 * α / 8)] : (1 - α) * (1 + 3 / (s : ℝ)) ≤ 1 - α / 8)
        (by positivity))).trans (mul_le_mul (by linarith only [hδ_le])
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ ℓ) (by positivity))
          (by positivity) (by linarith only [hδ_le, hα1]))
  exact agreementToSetCover_mem_no_log hWFb hBib hSb (by omega) hdL_pos
    (by simp only [P, explicitPartitionSystem_numPartitions, Gb, explicitParams, hRb, k, B₀])
    hSep hAgr hratio ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_left
      (le_trans (by positivity) hlogN_ge) (by linarith only [hα0])) (Nat.cast_nonneg _)).trans
      hlogN_dom) hAL_pos (by nlinarith only [(div_le_iff₀ (by linarith only [hα1])).1 hs1α,
        mul_le_mul_of_nonneg_left hlogN_ge (by linarith only [hα1] : 0 ≤ 1 - α)])

/-! ### Feige clock, quasipolynomial computability, and gap/approximation endpoints -/

/-- Feige quasipolynomial clock `(n + 2) ^ (c * (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1))`. -/
def feigeClock (c n : ℕ) : ℕ :=
  (n + 2) ^ (c * (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1))

/-- Defining equation for `feigeClock`. -/
@[simp, scoped grind =]
theorem feigeClock_eq (c n : ℕ) :
    feigeClock c n = (n + 2) ^ (c * (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1)) := by rfl

/-- Monotonicity of `feigeClock c` in the input length. -/
theorem feigeClock_mono {c m n : ℕ} (h : m ≤ n) : feigeClock c m ≤ feigeClock c n :=
  (Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left c
      (Nat.succ_le_succ (Nat.log_mono_right (Nat.add_le_add_right (Nat.log_mono_right
        (by omega)) 2)))))

/-- Every Feige clock class `DTIME enc (feigeClock c)` is contained in `QP enc`. -/
theorem DTIME_feigeClock_subset_QP {β : Type*} (enc : β ↪ List Bool) (c : ℕ) :
    Cslib.Complexity.DTIME enc (feigeClock c) ⊆ Cslib.Complexity.QP enc := by
  refine (Cslib.Complexity.DTIME_mono_of_eventually_le (t₂ := fun n => 2 ^ (Nat.log 2 n + 1) ^ 3)
    (Filter.eventually_atTop.2 ⟨max 4 (2 ^ (4 * c)), fun n hn => ?_⟩)).trans
    (Cslib.Complexity.DTIME_subset_QP 3)
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hnc : 4 * c ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).2 ((le_max_right _ _).trans hn)
  have hbase : n + 2 ≤ 2 ^ (2 * (Nat.log 2 n + 1)) := by
    have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have h1 : 2 ≤ 2 ^ (Nat.log 2 n + 1) :=
      (show 2 = 2 ^ 1 by decide).le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    calc n + 2 ≤ 2 ^ (Nat.log 2 n + 1) + 2 ^ (Nat.log 2 n + 1) := by omega
      _ = 2 ^ (Nat.log 2 n + 2) := by rw [pow_succ]; ring
      _ ≤ 2 ^ (2 * (Nat.log 2 n + 1)) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hexp : Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1 ≤ 2 * (Nat.log 2 n + 1) := by
    have h1 : Nat.log 2 (n + 2) ≤ Nat.log 2 (n * 2) := Nat.log_mono_right (by omega)
    have h2 : Nat.log 2 (n * 2) = Nat.log 2 n + 1 := Nat.log_mul_base (by decide) (by omega)
    have h3 : Nat.log 2 (Nat.log 2 (n + 2) + 2) ≤ Nat.log 2 (n + 2) + 2 :=
      Nat.log_le_self 2 _
    have h4 : 2 ≤ Nat.log 2 n :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).2 (by omega : 2 ^ 2 ≤ n)
    omega
  rw [feigeClock_eq]
  refine (Nat.pow_le_pow_left hbase _).trans ?_
  rw [← pow_mul]
  refine Nat.pow_le_pow_right (by decide) ?_
  have h1 : 2 * (Nat.log 2 n + 1) * (c * (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1)) ≤
      4 * c * (Nat.log 2 n + 1) ^ 2 := by
    calc 2 * (Nat.log 2 n + 1) * (c * (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1))
        ≤ 2 * (Nat.log 2 n + 1) * (c * (2 * (Nat.log 2 n + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left c hexp)
      _ = 4 * c * (Nat.log 2 n + 1) ^ 2 := by ring
  exact h1.trans (by
    rw [show (Nat.log 2 n + 1) ^ 3 = (Nat.log 2 n + 1) * (Nat.log 2 n + 1) ^ 2 by ring]
    exact Nat.mul_le_mul_right _ (by omega))

private theorem computableInPolyTime_feigeFuelExp (s Ck : ℕ) :
    ComputableInPolyTime (feigeFuelExp s Ck)
      (Encoded.Graph.encoding Encoded.encConstraintTable) encUnary := by
  have _ : ComputableInPolyTime (Nat.clog 2) encUnary encUnary :=
    binary_clog_two.comp unary_to_binary
  polytime [feigeFuelExp, feigeRounds, feigeTarget]

private theorem computableInPolyTime_feigeSetCoverCapped (s Ck : ℕ) :
    ComputableInPolyTime (feigeSetCoverCapped s Ck)
      (encProd (Encoded.Graph.encoding Encoded.encConstraintTable) encUnary)
      Cslib.Complexity.encSetCover := by
  have _ : ComputableInPolyTime (Nat.clog 2) encUnary encUnary :=
    binary_clog_two.comp unary_to_binary
  have _ : ComputableInPolyTime (fun k : ℕ => 128 ^ k) encUnary encNat := by
    rw [show (fun k : ℕ => 128 ^ k) = fun k => 2 ^ (7 * k) from funext fun k => by
      rw [show (128 : ℕ) = 2 ^ 7 by decide, ← pow_mul]]
    exact binary_two_pow.comp (by polytime)
  have _ := computableInPolyTime_boostProjGameTuples (8 * s)
  polytime [feigeSetCoverCapped, feigeRounds, feigeTarget, explicitParams]

private theorem pow_four_le_two_pow (m : ℕ) : (m + 1) ^ 4 ≤ 1024 * 2 ^ m := by
  have htay := Real.pow_div_factorial_le_exp (((m + 1 : ℕ) : ℝ) * Real.log 2) (by positivity) 4
  rw [show Real.exp (((m + 1 : ℕ) : ℝ) * Real.log 2) = 2 * (2 : ℝ) ^ m by
      rw [← Real.log_pow, Real.exp_log (by positivity), pow_succ'],
    show Nat.factorial 4 = 24 by decide] at htay
  have hhalf : (((m + 1 : ℕ) : ℝ) / 2) ^ 4 ≤ (((m + 1 : ℕ) : ℝ) * Real.log 2) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith [Cslib.ForMathlib.Real.half_le_log_two]) 4
  have h4R : ((m + 1 : ℕ) : ℝ) ^ 4 ≤ 1024 * (2 : ℝ) ^ m := by
    cast_nlinarith only [htay, hhalf, show ((m : ℝ) + 1) ^ 4 / 16 = (((m : ℝ) + 1) / 2) ^ 4 by ring,
      show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]
  exact_mod_cast h4R

private theorem pow_succ_add_one_le (n d : ℕ) : (n + 1) ^ d + 1 ≤ (n + 2) ^ (d + 1) := by
  rw [pow_succ]
  nlinarith [Nat.pow_le_pow_left (by omega : n + 1 ≤ n + 2) d, Nat.one_le_pow d (n + 2) (by omega)]

private theorem clog_two_mul_le {x a b : ℕ} (h : x ≤ a * b) :
    Nat.clog 2 x ≤ Nat.log 2 a + Nat.log 2 b + 2 :=
  Nat.clog_le_of_le_pow <| h.trans <| (Nat.mul_le_mul
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) a).le
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) b).le).trans_eq (by
      rw [← pow_add]
      congr 1
      omega)


/-- Logarithmic growth of `(regularBaseGame g).numRight` and doubly-logarithmic growth of
`feigeRounds Ck (regularBaseGame g).numRight` in the encoded input length of `g`. -/
theorem feigeRounds_le_log_log (Ck : ℕ) :
    ∃ L0 : ℕ, ∀ g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool),
      let n := (Encoded.Graph.encoding Encoded.encConstraintTable g).length
      Nat.clog 2 ((regularBaseGame g).numRight + 2) ≤ L0 * (Nat.log 2 (n + 2) + 1) ∧
        feigeRounds Ck (regularBaseGame g).numRight ≤
          Ck * (Nat.log 2 (L0 + 2) + 4) * (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1) := by
  obtain ⟨d0, hd0⟩ := computableInPolyTime_regularBaseGame.exists_computableInO_pow
  obtain ⟨c0, hc0⟩ := hd0.length_le
  set L0 := Nat.log 2 (c0 + 2) + d0 + 4
  refine ⟨L0, fun g => ?_⟩
  intro n
  have hlogB : Nat.clog 2 ((regularBaseGame g).numRight + 2) ≤ L0 * (Nat.log 2 (n + 2) + 1) := by
    have hB_len : (regularBaseGame g).numRight ≤ (encProjGame (regularBaseGame g)).length := by
      enc_len [encProjGame_apply]
    have hB_poly : (regularBaseGame g).numRight + 2 ≤ (c0 + 2) * (n + 2) ^ (d0 + 1) := by
      nlinarith [hB_len.trans (hc0 g), pow_succ_add_one_le n d0,
        Nat.one_le_pow (d0 + 1) (n + 2) (by omega)]
    exact Nat.clog_le_of_le_pow <| hB_poly.trans <|
      (Nat.mul_le_mul (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (c0 + 2)).le
        (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)).le _)).trans <|
      by
        rw [← pow_mul, ← pow_add]
        exact Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp only [L0]; nlinarith)
  have h3 := clog_two_mul_le (x := Nat.clog 2 ((regularBaseGame g).numRight + 2) + 2)
    (a := L0 + 2) (b := Nat.log 2 (n + 2) + 2) (by nlinarith only [hlogB])
  have hcl : Nat.clog 2 (Nat.clog 2 ((regularBaseGame g).numRight + 2) + 2) + 1 ≤
      (Nat.log 2 (L0 + 2) + 4) * (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1) := by
    nlinarith only [h3, Nat.succ_pos (Nat.log 2 (Nat.log 2 (n + 2) + 2))]
  exact ⟨hlogB, (Nat.mul_le_mul_left Ck hcl).trans_eq (by ring)⟩

/-- `O(log n * log log n)` upper bound on the fuel exponent `feigeFuelExp s Ck g` in terms of the
encoded input length of `g`. -/
theorem feigeFuelExp_le_log_log (s Ck : ℕ) :
    ∃ K : ℕ, ∀ g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool),
      let n := (Encoded.Graph.encoding Encoded.encConstraintTable g).length
      feigeFuelExp s Ck g ≤ K * (Nat.log 2 (n + 2) + 1) *
        (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1) := by
  obtain ⟨L0, hL0⟩ := feigeRounds_le_log_log Ck
  set Ck' := Ck * (Nat.log 2 (L0 + 2) + 4)
  set D := 8 * s
  set c₁ := 40000 * s * s
  set R := D * Nat.clog 2 baseRightDeg + Nat.clog 2 baseRightDeg + Nat.clog 2 baseExpanderDeg + 15
  set K_c2 := 2048 * (2048 * s * D) ^ 4 * (Nat.log 2 (7 * Ck' + 4) + 8) ^ 4
  set K_t := (1 + 16 * s * D) * (R + 5) * (Ck' + 1) * (L0 + 4)
  set K := c₁ ^ 4 + K_c2 + K_t
  refine ⟨K, fun g => ?_⟩
  set n := (Encoded.Graph.encoding Encoded.encConstraintTable g).length
  set B₀ := (regularBaseGame g).numRight
  set Ln := Nat.log 2 (n + 2) + 1
  set LLn := Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1
  obtain ⟨hlogB, hk_le⟩ : Nat.clog 2 (B₀ + 2) ≤ L0 * Ln ∧ feigeRounds Ck B₀ ≤ Ck' * LLn := hL0 g
  have hP1 : 1 ≤ Ln * LLn := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hc2_le : (2048 * s * D * (Nat.clog 2 (7 * feigeRounds Ck B₀ + 2) + 4)) ^ 4 ≤
      K_c2 * (Ln * LLn) := by
    have hlogk : Nat.clog 2 (7 * feigeRounds Ck B₀ + 2) + 4 ≤
        (Nat.log 2 (7 * Ck' + 4) + 8) * (Nat.log 2 (LLn + 1) + 1) := by
      have h3 := clog_two_mul_le (x := 7 * feigeRounds Ck B₀ + 2) (a := 7 * Ck' + 4) (b := LLn + 1)
        (by nlinarith only [Nat.mul_le_mul_left 7 hk_le, (Nat.succ_pos _ : 1 ≤ LLn)])
      nlinarith only [h3, Nat.succ_pos (Nat.log 2 (LLn + 1))]
    have hpow4 : (Nat.log 2 (LLn + 1) + 1) ^ 4 ≤ 2048 * (Ln * LLn) := by
      nlinarith only [(pow_four_le_two_pow (Nat.log 2 (LLn + 1))).trans
        (Nat.mul_le_mul_left 1024 (Nat.pow_log_le_self 2 (by omega))),
        Nat.le_mul_of_pos_left LLn (show 0 < Ln from Nat.succ_pos _), hP1]
    refine (((Nat.pow_le_pow_left (Nat.mul_le_mul_left (2048 * s * D) hlogk) 4).trans_eq
      (by rw [mul_pow, mul_pow _ (Nat.log 2 (LLn + 1) + 1), ← mul_assoc])).trans
      (Nat.mul_le_mul_left _ hpow4)).trans_eq ?_
    dsimp only [K_c2]
    rw [mul_left_comm _ 2048, ← mul_assoc, ← mul_assoc 2048]
  have htail : ∀ {a t : ℕ}, a ≤ 1 + 16 * s * D → t ≤ R →
      a * (feigeRounds Ck B₀ * (Nat.clog 2 B₀ + t) + 4) ≤ K_t * (Ln * LLn) := fun {a t} ha ht => by
    have hB1 := (Nat.clog_mono_right 2 (Nat.le_add_right B₀ 2)).trans hlogB
    have hR1 : R ≤ R * ((L0 + 4) * Ln) := Nat.le_mul_of_pos_right R (by positivity)
    have hp : feigeRounds Ck B₀ * (Nat.clog 2 B₀ + t) ≤
        (R + 1) * (Ck' + 1) * (L0 + 4) * (Ln * LLn) :=
      (Nat.mul_le_mul (hk_le.trans (Nat.mul_le_mul_right LLn (Nat.le_add_right Ck' 1)))
        (by nlinarith only [hB1, ht, hR1] : Nat.clog 2 B₀ + t ≤ (R + 1) * (L0 + 4) * Ln)).trans_eq
        (by ring)
    exact (Nat.mul_le_mul ha (Nat.add_le_add hp (Nat.le_mul_of_pos_right 4 (by positivity) :
      4 ≤ 4 * ((Ck' + 1) * (L0 + 4) * (Ln * LLn))))).trans_eq (by
      dsimp only [K_t]
      ring)
  have h4 (x : ℕ) : x * x * x * x = x ^ 4 := by ring
  dsimp only [feigeFuelExp, feigeTarget]
  rw [mul_assoc K Ln LLn, h4, h4]
  refine max_le ?_ ?_
  · refine (Nat.add_le_add (max_le
      ((Nat.le_mul_of_pos_right _ hP1).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
      (hc2_le.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))) ?_).trans_eq
      (Nat.add_mul (c₁ ^ 4 + K_c2) K_t (Ln * LLn)).symm
    simpa only [add_assoc] using htail (Nat.le_add_left _ 1) (by
      dsimp only [R, D]
      omega)
  · refine ((one_mul _).symm.le.trans (Nat.mul_le_mul_left 1 (Nat.le_add_right _ 4)) |>.trans
      ?_).trans (Nat.mul_le_mul_right _ (Nat.le_add_left K_t (c₁ ^ 4 + K_c2)))
    simpa only [add_assoc] using htail (Nat.le_add_right 1 (16 * s * D)) (by
      dsimp only [R]
      omega)

private theorem computableInO_of_feigeCapped {β : Type} {encOut : β ↪ List Bool}
    {s Ck : ℕ} {f : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool) × ℕ → β}
    (hf : ComputableInPolyTime f
      (encProd (Encoded.Graph.encoding Encoded.encConstraintTable) encUnary) encOut) :
    ∃ c : ℕ, ComputableInOWithOutput (fun g => f (g, 2 ^ feigeFuelExp s Ck g))
      (Encoded.Graph.encoding Encoded.encConstraintTable) encOut
      (fun g => feigeClock c (Encoded.Graph.encoding Encoded.encConstraintTable g).length)
      (fun g => feigeClock c (Encoded.Graph.encoding Encoded.encConstraintTable g).length) := by
  obtain ⟨C, D, hO⟩ := hf.exists_computableInO_pad (computableInPolyTime_feigeFuelExp s Ck)
  obtain ⟨K, hK⟩ := feigeFuelExp_le_log_log s Ck
  set c := 2 * D * K + D + C + 1
  have hbd : ∀ g, C * 2 ^ (D * feigeFuelExp s Ck g) *
      ((Encoded.Graph.encoding Encoded.encConstraintTable g).length + 1) ^ D ≤
      feigeClock c (Encoded.Graph.encoding Encoded.encConstraintTable g).length := fun g => by
    set n := (Encoded.Graph.encoding Encoded.encConstraintTable g).length
    set LLn := Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1
    have h2 : 2 ^ (Nat.log 2 (n + 2) + 1) ≤ (n + 2) ^ 2 := by
      rw [pow_succ, sq]
      exact Nat.mul_le_mul (Nat.pow_log_le_self 2 (by omega)) (by omega)
    have h1 : 2 ^ (D * feigeFuelExp s Ck g) ≤ (n + 2) ^ (2 * D * K * LLn) := by
      have ha : 2 ^ (D * feigeFuelExp s Ck g) ≤ (2 ^ (Nat.log 2 (n + 2) + 1)) ^ (D * K * LLn) := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide)
          ((Nat.mul_le_mul_left D (hK g)).trans_eq (by ring))
      exact ha.trans ((Nat.pow_le_pow_left h2 _).trans_eq <| by
        rw [← pow_mul]
        congr 1
        ring)
    have hC : C ≤ (n + 2) ^ (C * LLn) := Nat.lt_two_pow_self.le.trans <|
      (Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) C).trans <|
        Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right C (Nat.succ_pos _))
    have hD : (n + 1) ^ D ≤ (n + 2) ^ (D * LLn) := (Nat.pow_le_pow_left (by omega) D).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right D (Nat.succ_pos _)))
    rw [feigeClock_eq]
    have hmul : C * 2 ^ (D * feigeFuelExp s Ck g) * (n + 1) ^ D ≤
        (n + 2) ^ ((2 * D * K + D + C) * LLn) :=
      (Nat.mul_le_mul (Nat.mul_le_mul hC h1) hD).trans_eq <| by
        rw [← pow_add, ← pow_add]
        congr 1
        ring
    exact hmul.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right LLn (by omega)))
  exact ⟨c, hO.mono_le hbd hbd⟩

/-- Quasipolynomial time and output-length bound for `feigeSetCover s Ck`. -/
theorem computableInO_feigeSetCover (s Ck : ℕ) :
    ∃ c : ℕ, ComputableInOWithOutput (feigeSetCover s Ck)
      (Encoded.Graph.encoding Encoded.encConstraintTable) Cslib.Complexity.encSetCover
      (fun g => feigeClock c (Encoded.Graph.encoding Encoded.encConstraintTable g).length)
      (fun g => feigeClock c (Encoded.Graph.encoding Encoded.encConstraintTable g).length) :=
  computableInO_of_feigeCapped (computableInPolyTime_feigeSetCoverCapped s Ck)

/-- Quasipolynomial time and output-length bound for `feigeWeightedSetCover s Ck`. -/
theorem computableInO_feigeWeightedSetCover (s Ck : ℕ) :
    ∃ c : ℕ, ComputableInOWithOutput (feigeWeightedSetCover s Ck)
      (Encoded.Graph.encoding Encoded.encConstraintTable) Cslib.Complexity.encWeightedSetCover
      (fun g => feigeClock c (Encoded.Graph.encoding Encoded.encConstraintTable g).length)
      (fun g => feigeClock c (Encoded.Graph.encoding Encoded.encConstraintTable g).length) := by
  have hcap : ComputableInPolyTime
      (fun q : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool) × ℕ =>
        (⟨(feigeSetCoverCapped s Ck q).system.toWeighted, (feigeSetCoverCapped s Ck q).budget⟩ :
          Cslib.Complexity.WeightedSetCoverInstance))
      (encProd (Encoded.Graph.encoding Encoded.encConstraintTable) encUnary)
      Cslib.Complexity.encWeightedSetCover := by
    have _ := computableInPolyTime_feigeSetCoverCapped s Ck
    polytime
  exact computableInO_of_feigeCapped hcap


private theorem feigeClock_poly_comp (c0 cr dr dB : ℕ) :
    ∃ c : ℕ, ∀ n : ℕ,
      (((n + 1) ^ dr + feigeClock c0 (cr * ((n + 1) ^ dr + 1)) + 1) ^ dB) ≤
        feigeClock c n := by
  set E := cr + dr + 4
  set M := Nat.log 2 (E + 2) + 3
  refine ⟨(dB + 1) * (E * c0 * M + dr + 4), fun n => ?_⟩
  set m := cr * ((n + 1) ^ dr + 1)
  set LLn := Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1
  have hm_le : m + 2 ≤ (n + 2) ^ E := by
    have h1 : m + 2 ≤ (cr + 2) * ((n + 1) ^ dr + 1) := by
      dsimp only [m]
      nlinarith [Nat.succ_pos ((n + 1) ^ dr)]
    exact (h1.trans (Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) _)) (pow_succ_add_one_le n dr))).trans
      ((pow_add (n + 2) (cr + 2) (dr + 1)).symm.le.trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
  have hLLm : Nat.log 2 (Nat.log 2 (m + 2) + 2) + 1 ≤ M * LLn := by
    have h1 : m + 2 < 2 ^ (E * (Nat.log 2 (n + 2) + 1) + 1) :=
      (hm_le.trans ((Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)).le
        E).trans_eq (by rw [← pow_mul, mul_comm]))).trans_lt
        (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))
    have hlogm : Nat.log 2 (m + 2) + 2 ≤ (E + 2) * (Nat.log 2 (n + 2) + 2) := by
      have := (Nat.log_lt_iff_lt_pow (by decide) (by omega)).2 h1
      nlinarith
    have h2 := (Nat.log_lt_iff_lt_pow (by decide) (by omega)).2 <| hlogm.trans_lt <|
      (Nat.mul_lt_mul'' (Nat.lt_pow_succ_log_self (by decide) (E + 2))
        (Nat.lt_pow_succ_log_self (by decide) (Nat.log 2 (n + 2) + 2))).trans_eq
        (pow_add 2 _ _).symm
    dsimp only [M, LLn]
    nlinarith only [h2]
  set Q := E * c0 * M + dr + 2
  have hfc : feigeClock c0 m ≤ (n + 2) ^ (Q * LLn) :=
    (((Nat.pow_le_pow_left hm_le _).trans (Nat.pow_le_pow_right (by positivity)
      (Nat.mul_le_mul_left c0 hLLm))).trans_eq (by rw [← pow_mul, mul_assoc, mul_assoc]) :
      feigeClock c0 m ≤ (n + 2) ^ (E * c0 * M * LLn)).trans
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right LLn (by omega)))
  have hsum : (n + 1) ^ dr + feigeClock c0 m + 1 ≤ (n + 2) ^ ((E * c0 * M + dr + 4) * LLn) := by
    have h1 : (n + 1) ^ dr ≤ (n + 2) ^ (Q * LLn) := (Nat.pow_le_pow_left (by omega) dr).trans
      (Nat.pow_le_pow_right (by omega)
        ((by omega : dr ≤ Q).trans (Nat.le_mul_of_pos_right Q (Nat.succ_pos _))))
    have h3 : 1 ≤ (n + 2) ^ (Q * LLn) := Nat.one_le_pow _ _ (by omega)
    have h4 : 3 ≤ (n + 2) ^ (2 * LLn) := le_trans (by decide : 3 ≤ 2 ^ 2)
      ((Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) 2).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
    exact ((by omega : _ ≤ 3 * (n + 2) ^ (Q * LLn)).trans
      (Nat.mul_le_mul_right _ h4)).trans_eq ((pow_add (n + 2) _ _).symm.trans (congrArg
        ((n + 2) ^ ·) (show 2 * LLn + (E * c0 * M + dr + 2) * LLn = _ by ring)))
  exact (Nat.pow_le_pow_left hsum dB).trans <| by
    rw [feigeClock_eq, ← pow_mul,
      show (E * c0 * M + dr + 4) * LLn * dB = dB * (E * c0 * M + dr + 4) * LLn by ring]
    exact Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_right LLn (Nat.mul_le_mul_right _ (Nat.le_succ dB)))

private theorem feige_gap_quasipoly_inapprox_core {Inst : Type} {encI : Inst ↪ List Bool}
    {f : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool) → Inst}
    {Q : Cslib.Complexity.PromiseProblem Inst}
    (hfO : ∃ c0, ComputableInOWithOutput f
      (Encoded.Graph.encoding Encoded.encConstraintTable) encI
      (fun g => feigeClock c0 (Encoded.Graph.encoding Encoded.encConstraintTable g).length)
      (fun g => feigeClock c0 (Encoded.Graph.encoding Encoded.encConstraintTable g).length))
    (hyes : ∀ g, (g.toGraph id).Satisfiable → f g ∈ Q.yes)
    (hno : ∀ g, 1 / (2 : ℝ) ^ 61 ≤ (g.toGraph id).unsatVal → f g ∈ Q.no)
    (hP : Q ∈ Cslib.Complexity.PromiseP encI) {β : Type} (enc : β ↪ List Bool) :
    Cslib.Complexity.NP enc ⊆ (⋃ c : ℕ, Cslib.Complexity.DTIME enc (feigeClock c)) ∧
      Cslib.Complexity.NP enc ⊆ Cslib.Complexity.QP enc := by
  obtain ⟨c0, hf⟩ := hfO
  obtain ⟨B, hBP, hB_yes, hB_no⟩ := hP
  obtain ⟨dB, hB_dtime⟩ := Cslib.Complexity.mem_P_iff_exists_mem_DTIME.1 hBP
  have hsub : Cslib.Complexity.NP enc ⊆ ⋃ c : ℕ, Cslib.Complexity.DTIME enc (feigeClock c) := by
    intro L hL
    obtain ⟨r, hr_poly, hr_yes, hr_no⟩ := Cslib.Complexity.GapTwoCSP_npHard enc L hL
    obtain ⟨dr, hrO⟩ := hr_poly.exists_computableInO_pow
    obtain ⟨cr, hcr⟩ := hrO.length_le
    have hcomp := hf.comp hrO
    obtain ⟨cf, hcf⟩ := hcomp.length_le
    obtain ⟨c, hc⟩ := feigeClock_poly_comp c0 cr dr (dB + 1)
    have hpre : (f ∘ r) ⁻¹' B = L := Set.ext fun x => ⟨fun hfx => by
      by_contra hx
      have := (Cslib.Complexity.mem_no_GapTwoCSP (by norm_num)).1 (hr_no hx)
      exact Set.disjoint_left.1 hB_no hfx (hno (r x) (by linarith)),
      fun hx => hB_yes (hyes (r x) (Cslib.Complexity.mem_yes_GapTwoCSP.1 (hr_yes hx)))⟩
    refine Set.mem_iUnion.2 ⟨c, hpre ▸ Cslib.Complexity.preimage_mem_DTIME (C := cf ^ dB + 1)
      hB_dtime hcomp fun x => ?_⟩
    set n := (enc x).length
    set Sx := (n + 1) ^ dr + feigeClock c0
      (Encoded.Graph.encoding Encoded.encConstraintTable (r x)).length
    set M := (n + 1) ^ dr + feigeClock c0 (cr * ((n + 1) ^ dr + 1)) + 1
    have hSx : Sx + 1 ≤ M :=
      Nat.add_le_add_right (Nat.add_le_add_left (feigeClock_mono (hcr x)) _) 1
    have hOut : (encI (f (r x))).length ^ dB ≤ cf ^ dB * M ^ (dB + 1) :=
      ((Nat.pow_le_pow_left (hcf x) dB).trans_eq (Nat.mul_pow _ _ _)).trans <|
        Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hSx dB).trans
          (Nat.pow_le_pow_right (by omega) (Nat.le_succ dB)))
    exact ((Nat.add_le_add ((Nat.le_succ Sx).trans (hSx.trans
      (Nat.le_self_pow (Nat.succ_ne_zero dB) M)) : Sx ≤ M ^ (dB + 1)) hOut).trans_eq
      (by ring)).trans ((Nat.mul_le_mul_left _ (hc n)).trans (Nat.le_add_right _ _))
  exact ⟨hsub, hsub.trans (Set.iUnion_subset fun c => DTIME_feigeClock_subset_QP enc c)⟩

private theorem exists_feigeParams {α : ℝ} (hα0 : 0 < α) :
    ∃ s Ck : ℕ, 2 ≤ s ∧ 8 / α ≤ (s : ℝ) ∧ 4 / (1 - α) ≤ (s : ℝ) ∧ 8 * s ≤ Ck ∧
      ∀ B : ℕ,
        128 * ((8 * s : ℕ) : ℝ) ^ 2 * (feigeTarget s (feigeRounds Ck B) B : ℝ) ^ 4 / α ^ 2 ≤
          Real.exp (baseGap ^ 2 * (feigeRounds Ck B : ℝ) / 3200) := by
  obtain ⟨Ck, hCk, hgap⟩ := exists_feigeCk hα0 (max (Nat.ceil (8 / α)) (Nat.ceil (4 / (1 - α))) + 2)
  exact ⟨_, Ck, by omega,
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_left _ _) (Nat.le_add_right _ 2)),
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) (Nat.le_add_right _ 2)),
    hCk, hgap⟩

/-- Quasipolynomial `(1 - α) ln N` gap-decision inapproximability reduction for unweighted Set
Cover (intermediate endpoint toward the threshold framework of [Feige1998]): for every
`α ∈ (0, 1)`, if `GapSetCoverFn (fun S => (1 - α) * Real.log S.ground.length)` is in `PromiseP`,
then `NP ⊆ DTIME(n^{O(log log n)})` and `NP ⊆ QP`. -/
theorem feige_setCover_gap_quasipoly_inapprox {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hP : Cslib.Complexity.GapSetCoverFn
      (fun S => (1 - α) * Real.log (S.ground.length : ℝ)) ∈
      Cslib.Complexity.PromiseP Cslib.Complexity.encSetCover)
    {β : Type} (enc : β ↪ List Bool) :
    Cslib.Complexity.NP enc ⊆ (⋃ c : ℕ, Cslib.Complexity.DTIME enc (feigeClock c)) ∧
      Cslib.Complexity.NP enc ⊆ Cslib.Complexity.QP enc := by
  obtain ⟨s, Ck, hs, hsα, hs1α, hCk, hgap⟩ := exists_feigeParams hα0
  exact feige_gap_quasipoly_inapprox_core (computableInO_feigeSetCover s Ck)
    (fun g hsat => feigeSetCover_complete hs hCk hsat _)
    (fun g hu => feigeSetCover_sound hα0 hα1 hsα hs1α hCk hu (hgap _))
    hP enc

/-- Quasipolynomial `(1 - α) ln N` gap-decision inapproximability reduction for weighted Set
Cover (intermediate endpoint toward the threshold framework of [Feige1998]): for every
`α ∈ (0, 1)`, if `GapWeightedSetCoverFn (fun W => (1 - α) * Real.log W.ground.length)` is in
`PromiseP`, then `NP ⊆ DTIME(n^{O(log log n)})` and `NP ⊆ QP`. -/
theorem feige_weightedSetCover_gap_quasipoly_inapprox {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hP : Cslib.Complexity.GapWeightedSetCoverFn
      (fun W => (1 - α) * Real.log (W.ground.length : ℝ)) ∈
      Cslib.Complexity.PromiseP Cslib.Complexity.encWeightedSetCover)
    {β : Type} (enc : β ↪ List Bool) :
    Cslib.Complexity.NP enc ⊆ (⋃ c : ℕ, Cslib.Complexity.DTIME enc (feigeClock c)) ∧
      Cslib.Complexity.NP enc ⊆ Cslib.Complexity.QP enc := by
  obtain ⟨s, Ck, hs, hsα, hs1α, hCk, hgap⟩ := exists_feigeParams hα0
  exact feige_gap_quasipoly_inapprox_core (computableInO_feigeWeightedSetCover s Ck)
    (fun g hsat => by
      have hy := Cslib.Complexity.mem_yes_GapSetCoverFn.1 (feigeSetCover_complete hs hCk hsat
        (fun S => (1 - α) * Real.log (S.ground.length : ℝ)))
      rw [Cslib.Complexity.mem_yes_GapWeightedSetCoverFn, feigeWeightedSetCover_eq]
      exact ⟨(Cslib.Complexity.coverable_toWeighted_iff _).2 hy.1,
        (Cslib.Complexity.optCoverWeight_toWeighted _).trans_le hy.2⟩)
    (fun g hu => by
      have hn := Cslib.Complexity.mem_no_GapSetCoverFn.1
        (feigeSetCover_sound hα0 hα1 hsα hs1α hCk hu (hgap _))
      rw [Cslib.Complexity.mem_no_GapWeightedSetCoverFn, feigeWeightedSetCover_eq,
        Cslib.Complexity.coverable_toWeighted_iff, Cslib.Complexity.optCoverWeight_toWeighted]
      exact hn)
    hP enc

private theorem gapOpt_log_decider_polyTime {α₀ Inst : Type} {enc : α₀ ↪ List Bool}
    {encInst : Inst ↪ List Bool} {sys : Inst → α₀} {budget : Inst → ℕ} {groundLen cost : α₀ → ℕ}
    (p q M : ℕ) (hsys : ComputableInPolyTime sys encInst enc)
    (hbudget : ComputableInPolyTime budget encInst encNat)
    (hground : ComputableInPolyTime groundLen enc encUnary)
    (hcost : ComputableInPolyTime cost enc encNat) :
    ComputableInPolyTime (fun x : Inst => decide (groundLen (sys x) < 2) ||
      decide (cost (sys x) ≤ budget x) ||
      decide (q * M * cost (sys x) ≤ p * (Nat.log 2 (groundLen (sys x) ^ M) + 1) * budget x))
      encInst encBool := by
  have hlog_eq (n : ℕ) (hn : 1 ≤ n) : Nat.log 2 n + 1 = n.size :=
    le_antisymm ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).2 (Nat.lt_size_self n))
      (Nat.size_le.2 (Nat.lt_pow_succ_log_self (by decide) n))
  have hgs := hground.comp hsys
  have _ := binary_pow' (unary_to_binary.comp hgs) (const M)
  have _ := hcost.comp hsys
  refine Eq.mp (congrArg (ComputableInPolyTime · encInst encBool) (funext fun x => ?_))
    (by polytime : ComputableInPolyTime (fun x : Inst => decide (groundLen (sys x) < 2) ||
      decide (cost (sys x) ≤ budget x) ||
      decide (q * M * cost (sys x) ≤ p * (groundLen (sys x) ^ M).size * budget x)) encInst encBool)
  by_cases h : groundLen (sys x) < 2
  · simp [h]
  · simp only [h, decide_false, Bool.false_or,
      hlog_eq _ (Nat.one_le_pow M _ (by omega : 0 < groundLen (sys x)))]

private theorem gapOpt_log_mem_PromiseP_of_approx {α₀ σ Inst : Type} {enc : α₀ ↪ List Bool}
    {encInst : Inst ↪ List Bool} {sys : Inst → α₀} {budget : Inst → ℕ}
    {groundLen opt cost : α₀ → ℕ} {P : Cslib.Complexity.MinOptProblem α₀ σ} {A : α₀ → σ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hsys : ComputableInPolyTime sys encInst enc)
    (hbudget : ComputableInPolyTime budget encInst encNat)
    (hground : ComputableInPolyTime groundLen enc encUnary)
    (hcost : ComputableInPolyTime cost enc encNat)
    (happrox : P.IsApprox (fun S => max 1 ((1 - α) * Real.log (groundLen S : ℝ))) A)
    (hopt : ∀ x, P.opt x = (opt x : ℝ)) (hcost_eq : ∀ x, P.cost x (A x) = (cost x : ℝ))
    (G : Cslib.Complexity.PromiseProblem Inst)
    (hyes : ∀ x, x ∈ G.yes → P.IsValid (sys x) ∧ opt (sys x) ≤ budget x)
    (hno : ∀ x, x ∈ G.no → P.IsValid (sys x) ∧
      (1 - α / 2) * Real.log (groundLen (sys x) : ℝ) * budget x ≤ opt (sys x) ∧
      (budget x : ℝ) < (1 - α / 2) * Real.log (groundLen (sys x) : ℝ) * budget x) :
    G ∈ Cslib.Complexity.PromiseP encInst := by
  have hlog2 : 0 < Real.log 2 := by linarith only [Cslib.ForMathlib.Real.half_le_log_two]
  obtain ⟨p, q, hq, hlow, hhigh⟩ := exists_nat_div_nat_btwn (by nlinarith only [hα1, hlog2])
    (by nlinarith only [hα0, hlog2] : (1 - α) * Real.log 2 < (1 - α / 2) * Real.log 2)
  set δ := (1 - α / 2) * Real.log 2 * (q : ℝ) - (p : ℝ)
  have hδ : 0 < δ := sub_pos.2 ((div_lt_iff₀ (by positivity : (0 : ℝ) < q)).1 hhigh)
  set M := Nat.ceil ((p : ℝ) / δ) + 1
  have hMp : (p : ℝ) < δ * (M : ℝ) := mul_comm (M : ℝ) δ ▸ (div_lt_iff₀ hδ).1
    (lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast Nat.lt_succ_self _))
  refine Cslib.Complexity.mem_PromiseP_iff.2 ⟨_,
    gapOpt_log_decider_polyTime p q M hsys hbudget hground hcost, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨hxV, hk⟩ := hyes x hx
    have hcb_le := hcost_eq _ ▸ hopt _ ▸ (happrox _ hxV).2
    dsimp only at hcb_le ⊢
    set N := groundLen (sys x)
    rcases le_total ((1 - α) * Real.log (N : ℝ)) 1 with h1 | h1
    · simp only [Bool.or_true, Bool.true_or, decide_eq_true (show cost (sys x) ≤ budget x by
        exact_mod_cast (hcb_le.trans (by rw [max_eq_left h1, one_mul])).trans (Nat.cast_le.2 hk))]
    · have hN0 : 0 < N := Nat.pos_of_ne_zero fun h => by norm_num [h, Real.log_zero] at h1
      have hlogN : 0 ≤ Real.log (N : ℝ) := by nlinarith only [h1, hα1]
      have hlog_ub : (M : ℝ) * Real.log (N : ℝ) ≤
          ((Nat.log 2 (N ^ M) + 1 : ℕ) : ℝ) * Real.log 2 := by
        simpa only [Nat.cast_pow, Real.log_pow] using Real.log_le_log
          (Nat.cast_pos.2 (Nat.pow_pos hN0)) (by exact_mod_cast
            (Nat.lt_pow_succ_log_self (by decide) (N ^ M)).le : ((N ^ M : ℕ) : ℝ) ≤ (2 : ℝ) ^ _)
      have h2 : (q : ℝ) * (M : ℝ) * ((1 - α) * Real.log (N : ℝ)) ≤
          (p : ℝ) * ((Nat.log 2 (N ^ M) + 1 : ℕ) : ℝ) := by
        nlinarith only [(lt_div_iff₀ (by positivity : (0 : ℝ) < q)).1 hlow, hlog_ub,
          mul_nonneg (Nat.cast_nonneg M) hlogN, hα1, hlog2]
      simp only [Bool.or_true, decide_eq_true (show q * M * cost (sys x) ≤
          p * (Nat.log 2 (N ^ M) + 1) * budget x by
        exact_mod_cast (show (q : ℝ) * (M : ℝ) * (cost (sys x) : ℝ) ≤
            (p : ℝ) * ((Nat.log 2 (N ^ M) + 1 : ℕ) : ℝ) * (budget x : ℝ) by
          nlinarith only [h2, (max_eq_right h1 ▸ hcb_le).trans (mul_le_mul_of_nonneg_left
            (Nat.cast_le.2 hk) (by nlinarith only [hα1, hlogN])),
            show (0 : ℝ) ≤ (q : ℝ) * (M : ℝ) by positivity, Nat.cast_nonneg (α := ℝ) (budget x)]))]
  · obtain ⟨hxV, hopt_ge, hlt_k⟩ := hno x hx
    set N := groundLen (sys x)
    have hN2 : 2 ≤ N := Nat.le_of_not_lt fun hlt2 => by
      rcases (show N = 0 ∨ N = 1 by omega) with h | h <;> simp [N, h] at hlt_k <;>
        linarith only [hlt_k, Nat.cast_nonneg (α := ℝ) (budget x)]
    have hopt_le := hcost_eq _ ▸ hopt _ ▸ P.opt_le _ _ hxV (happrox _ hxV).1
    have hcb : ¬ cost (sys x) ≤ budget x := fun h => not_le_of_gt
      (by linarith only [hlt_k, hopt_ge, hopt_le] : (budget x : ℝ) < cost (sys x)) (Nat.cast_le.2 h)
    have h2 : (p : ℝ) * ((Nat.log 2 (N ^ M) : ℝ) + 1) <
        (q : ℝ) * (M : ℝ) * ((1 - α / 2) * Real.log (N : ℝ)) := by
      have hlog_lb : (Nat.log 2 (N ^ M) : ℝ) * Real.log 2 ≤ (M : ℝ) * Real.log (N : ℝ) := by
        simpa only [Nat.cast_pow, Real.log_pow] using Real.log_le_log (by positivity)
          (by exact_mod_cast Nat.pow_log_le_self 2 (pow_ne_zero M (by omega)) :
            (2 : ℝ) ^ Nat.log 2 (N ^ M) ≤ ((N ^ M : ℕ) : ℝ))
      nlinarith only [hMp, mul_le_mul_of_nonneg_left (Nat.cast_le.2 ((Nat.le_log_iff_pow_le
        (by decide) (pow_ne_zero M (by omega))).2 (Nat.pow_le_pow_left hN2 M))) hδ.le,
        mul_le_mul_of_nonneg_left hlog_lb (by nlinarith only [show (0 : ℝ) < q by positivity, hα1] :
          (0 : ℝ) ≤ (q : ℝ) * (1 - α / 2)), show δ = (1 - α / 2) * Real.log 2 * q - p from rfl]
    simp only [N, show ¬ N < 2 by omega, hcb, decide_false, Bool.false_or, decide_eq_false_iff_not,
      not_le]
    exact_mod_cast (show (p : ℝ) * ((Nat.log 2 (N ^ M) : ℝ) + 1) * (budget x : ℝ) <
        (q : ℝ) * (M : ℝ) * (cost (sys x) : ℝ) by
      nlinarith only [h2, hopt_ge, hopt_le,
        (Nat.cast_nonneg (α := ℝ) (budget x)).lt_of_ne' (fun h => by linarith only [h ▸ hlt_k]),
        show (0 : ℝ) < (q : ℝ) * (M : ℝ) by positivity])

/-- Quasipolynomial `max 1 ((1 - α) ln N)` approximation inapproximability reduction for unweighted
Set Cover (intermediate endpoint toward the threshold framework of [Feige1998]): for every
`α ∈ (0, 1)`, if unweighted Set Cover admits a polynomial-time
`max 1 ((1 - α) ln N)`-approximation algorithm, then `NP ⊆ DTIME(n^{O(log log n)})` and
`NP ⊆ QP`. -/
theorem feige_setCover_quasipoly_inapprox {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {A : Cslib.Complexity.SetSystem → List ℕ}
    (hA : ComputableInPolyTime A Cslib.Complexity.encSetSystem (encList encNat))
    (happrox : Cslib.Complexity.minSetCover.IsApprox
      (fun S => max 1 ((1 - α) * Real.log (S.ground.length : ℝ))) A)
    {β : Type} (enc : β ↪ List Bool) :
    Cslib.Complexity.NP enc ⊆ (⋃ c : ℕ, Cslib.Complexity.DTIME enc (feigeClock c)) ∧
      Cslib.Complexity.NP enc ⊆ Cslib.Complexity.QP enc :=
  feige_setCover_gap_quasipoly_inapprox (by linarith) (by linarith)
    (gapOpt_log_mem_PromiseP_of_approx hα0 hα1
      Cslib.Complexity.encSetCover_system_deg.computableInPolyTime
      Cslib.Complexity.encSetCover_budget_deg.computableInPolyTime
      (length_list' Cslib.Complexity.encSetSystem_ground_deg.computableInPolyTime)
      ((length_list_binary encNat).comp hA) happrox (fun _ => rfl) (fun _ => rfl) _
      (fun _ => Cslib.Complexity.mem_yes_GapSetCoverFn.1)
      (fun _ => Cslib.Complexity.mem_no_GapSetCoverFn.1)) enc

/-- Quasipolynomial `max 1 ((1 - α) ln N)` approximation inapproximability reduction for weighted
Set Cover (intermediate endpoint toward the threshold framework of [Feige1998]): for every
`α ∈ (0, 1)`, if weighted Set Cover admits a polynomial-time
`max 1 ((1 - α) ln N)`-approximation algorithm, then `NP ⊆ DTIME(n^{O(log log n)})` and
`NP ⊆ QP`. -/
theorem feige_weightedSetCover_quasipoly_inapprox {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {A : Cslib.Complexity.WeightedSetSystem → List ℕ}
    (hA : ComputableInPolyTime A Cslib.Complexity.encWeightedSetSystem (encList encNat))
    (happrox : Cslib.Complexity.minWeightedSetCover.IsApprox
      (fun W => max 1 ((1 - α) * Real.log (W.ground.length : ℝ))) A)
    {β : Type} (enc : β ↪ List Bool) :
    Cslib.Complexity.NP enc ⊆ (⋃ c : ℕ, Cslib.Complexity.DTIME enc (feigeClock c)) ∧
      Cslib.Complexity.NP enc ⊆ Cslib.Complexity.QP enc :=
  feige_weightedSetCover_gap_quasipoly_inapprox (by linarith) (by linarith)
    (gapOpt_log_mem_PromiseP_of_approx hα0 hα1
      Cslib.Complexity.encWeightedSetCover_system_deg.computableInPolyTime
      Cslib.Complexity.encWeightedSetCover_budget_deg.computableInPolyTime
      (length_list' Cslib.Complexity.encWeightedSetSystem_ground_deg.computableInPolyTime)
      (binary_sum.comp (mapWithInput hA (Cslib.Complexity.encWeightedSet_weight_polyTime
        (listGetD_binary (⟨[], 0⟩ : Cslib.Complexity.WeightedSet) (by polytime) (by polytime)))))
      happrox (fun _ => rfl) (fun _ => rfl) _
      (fun _ => Cslib.Complexity.mem_yes_GapWeightedSetCoverFn.1)
      (fun _ => Cslib.Complexity.mem_no_GapWeightedSetCoverFn.1)) enc

end Cslib.PCP

end


/-! ### Boundary and non-vacuity checks -/

namespace Cslib.PCP

-- Concrete non-vacuity witness for `feigeClock`: `feigeClock 1 2 = 4 ^ 3 = 64`.
private example : feigeClock 1 2 = 64 := by decide

-- Concrete non-vacuity witness for `feigeRounds`: `feigeRounds 1 2 = 3`.
private example : feigeRounds 1 2 = 3 := by decide

-- Non-vacuity witness: an optimal cover selector satisfies the unweighted `max 1 ((1 - α) ln N)`
-- approximation predicate for every `α`.
private example (α : ℝ) :
    ∃ A : Cslib.Complexity.SetSystem → List ℕ,
      Cslib.Complexity.minSetCover.IsApprox
        (fun S => max 1 ((1 - α) * Real.log (S.ground.length : ℝ))) A := by
  classical
  refine ⟨fun S => if h : Cslib.Complexity.minSetCover.IsValid S then
      (Cslib.Complexity.minSetCover.exists_opt S h).choose else [], fun S hS => ?_⟩
  simp only [hS, ↓reduceDIte]
  exact (Cslib.Complexity.minSetCover.exists_opt S hS).choose_spec.imp id fun h =>
    h.le.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_left _ _))

-- Non-vacuity witness: an optimal weighted cover selector satisfies the weighted
-- `max 1 ((1 - α) ln N)` approximation predicate for every `α`.
private example (α : ℝ) :
    ∃ A : Cslib.Complexity.WeightedSetSystem → List ℕ,
      Cslib.Complexity.minWeightedSetCover.IsApprox
        (fun W => max 1 ((1 - α) * Real.log (W.ground.length : ℝ))) A := by
  classical
  refine ⟨fun W => if h : Cslib.Complexity.minWeightedSetCover.IsValid W then
      (Cslib.Complexity.minWeightedSetCover.exists_opt W h).choose else [], fun W hW => ?_⟩
  simp only [hW, ↓reduceDIte]
  exact (Cslib.Complexity.minWeightedSetCover.exists_opt W hW).choose_spec.imp id fun h =>
    h.le.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_left _ _))

end Cslib.PCP
