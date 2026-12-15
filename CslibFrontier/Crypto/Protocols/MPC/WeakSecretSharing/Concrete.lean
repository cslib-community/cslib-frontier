/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.ICSignature.CutAndChoose
public import CslibFrontier.Crypto.Protocols.MPC.WeakSecretSharing.Reveal
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.Negligible

/-!
# Concrete security of IC-vector weak secret sharing

This module packages the finite information-theoretic and computational security theorems of the
Rabin–Ben-Or ([RabinBenOr1989]) IC-vector weak secret sharing protocol (`Verification` and
`Reveal`) into concrete `Game.SuccWithin` bounds, regime thresholds, asymptotic `Negligible`
recoveries, multi-pair `CutChoose` IC-unforgeability reductions, `CloseTo` imperfect-challenge
stability, and tightness/break refutations.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.phase2FailBound`: non-asymptotic `ℝ≥0` Phase-2
  cut-and-choose error bound `m * (m - 1) / (2 * k).choose k`.
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.privateVerifFailGame`: Boolean game measuring
  failure of `PrivateVerificationConsistent` over uniform `Challenges n k`.
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.CorruptDealerStrategy`: dealer strategy paired
  with a Phase-2 transcript invariant (`HonestPhase2`) for honest parties `H`.
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.corruptDealerCheatGame`: Boolean game measuring
  whether a corrupt dealer avoids disqualification in Phase 3 without committing to the revealed
  secret.
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.honestDealerForgeBound`: multi-pair `CutChoose`
  forgery bound `(c * m * k : ℝ≥0) * ((q - 1 : ℕ) : ℝ≥0)⁻¹`.
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.PairICSecret`: per-pair raw `icBatchGen` masking
  and key randomness.
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.HonestDealerForgeView`: adversary view for an
  honest-dealer Phase-3 disqualification attempt, seeing Phase-1 batch signatures and revealed
  check vectors.
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.honestDealerDisqualifyGame`: honest-dealer Phase
  1–3 experiment measuring `Disqualified` against an `HonestDealerForgeView` coalition.
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.halfCheckDealer`: explicit general-`k` corrupt
  dealer passing `k` of `2 * k` check vectors on pair `(i₀, j₀)` and failing the remaining `k`.
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.halfCheckCorruptStrategy`: two-honest-party Phase-2
  strategy achieving `1 / (2 * k).choose k` in `corruptDealerCheatGame`.
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.equivocatePoly`: degree-`≤ |H|` vanishing
  polynomial demonstrating secret equivocation when `|H| ≤ t`.

## Main results

* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.two_pow_le_centralBinom`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.phase2FailBound_lt_one`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.phase2FailBound_le_inv_two_pow`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.negligible_phase2FailBound`: `< 1` threshold,
  exponential `2⁻¹ ^ s` slack via `2 ^ k ≤ (2 * k).choose k`, and `Negligible` recovery.
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.succProbability_privateVerifFailGame_le`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.privateVerifFail_succWithin`: concrete `SuccWithin`
  bound for `privateVerifFailGame`.
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.succProbability_corruptDealerCheatGame_le`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.corruptDealerCheat_succWithin`: concrete
  `SuccWithin` bound for `corruptDealerCheatGame`.
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.honestDealerForgeBound_lt_one`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.honestDealerForgeBound_le_inv_two_pow`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.honestDealer_noForge_succWithin`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.succProbability_honestDealerDisqualifyGame_le`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.honestDealerDisqualify_succWithin`: deterministic
  completeness and multi-pair `CutChoose` unforgeability reduction for honest-dealer Phase 1–3.
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.succProbability_privateVerifFail_noisy_le`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.privateVerifFail_noisy_succWithin`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.succProbability_corruptDealerCheat_noisy_le`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.corruptDealerCheat_noisy_succWithin`: stability
  under `CloseTo` imperfect verification challenges.
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.privateVerifFail_kZero_break`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.privateVerifFail_halfCheck_sharp`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.corruptDealerCheat_halfCheck_sharp`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.threshold_equivocation_break`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.honestDealer_corruptFraming_break`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.constantChallenge_break`: `k = 0` failure, exact
  `1 / (2k choose k)` sharpness (`SuccWithin.not_of_lt`), and parameter-regime breaks (`|H| ≤ t`,
  `|Hᶜ| ≥ t + 1`, and constant challenges).

## References

* [T. Rabin, M. Ben-Or, *Verifiable Secret Sharing and Multiparty Protocols with Honest
  Majority*][RabinBenOr1989], STOC 1989, Section 3 (pp. 75–79).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.WeakSecretSharing

open Cslib.Crypto
open Cslib.Crypto.Protocols.MPC.ICSignature
open Cslib.Probability
open scoped ENNReal NNReal

private theorem pmf_apply_true_eq (p : PMF Bool) : p true = p.toOuterMeasure {true} := by
  simp

/-! ### 1. Concrete Phase-2 and Phase-3 security bounds -/

/-- Non-asymptotic Phase-2/3 cut-and-choose failure bound `m * (m - 1) / (2 * k).choose k` in
`ℝ≥0`, where `m = |H|` is the number of honest parties and `k` is the cut-and-choose parameter. -/
@[expose] noncomputable def phase2FailBound (m k : ℕ) : ℝ≥0 :=
  ((m * (m - 1) : ℕ) : ℝ≥0) * ((2 * k).choose k : ℝ≥0)⁻¹

private theorem coe_phase2FailBound (m k : ℕ) :
    (phase2FailBound m k : ℝ≥0∞) =
      ((m * (m - 1) : ℕ) : ℝ≥0∞) * ((2 * k).choose k : ℝ≥0∞)⁻¹ := by
  have hpos : (2 * k).choose k ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  simp only [phase2FailBound, ENNReal.coe_mul, ENNReal.coe_inv (Nat.cast_ne_zero.mpr hpos),
    ENNReal.coe_natCast]

/-- Elementary binomial lower bound `2 ^ k ≤ (2 * k).choose k`. -/
theorem two_pow_le_centralBinom : ∀ k : ℕ, 2 ^ k ≤ (2 * k).choose k
  | 0 => le_rfl
  | k + 1 => by
      have ih := two_pow_le_centralBinom k
      have hsucc : (2 * (k + 1)).choose (k + 1) =
          (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) := by
        simpa [Nat.mul_add, Nat.add_assoc] using Nat.choose_succ_succ (2 * k + 1) k
      have hsymm : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
        rw [← Nat.choose_symm (by omega : k + 1 ≤ 2 * k + 1)]
        congr 1
        omega
      have hle : (2 * k).choose k ≤ (2 * k + 1).choose k :=
        Nat.choose_le_choose k (by omega)
      calc
        2 ^ (k + 1) = 2 * 2 ^ k := by ring
        _ ≤ 2 * (2 * k).choose k := Nat.mul_le_mul_left 2 ih
        _ ≤ 2 * (2 * k + 1).choose k := Nat.mul_le_mul_left 2 hle
        _ = (2 * (k + 1)).choose (k + 1) := by rw [hsucc, hsymm]; ring

/-- Non-trivial (`< 1`) concrete threshold for `phase2FailBound`. -/
theorem phase2FailBound_lt_one {m k : ℕ} (hlt : m * (m - 1) < (2 * k).choose k) :
    phase2FailBound m k < 1 := by
  have hpos : (0 : ℝ≥0) < ((2 * k).choose k : ℝ≥0) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [phase2FailBound, mul_inv_lt_iff₀ hpos, one_mul]
  exact Nat.cast_lt.mpr hlt

/-- Exponential `2⁻¹ ^ s` slack bound for `phase2FailBound` whenever `m ≤ 2 ^ b` and
`2 * b + s ≤ k`. -/
theorem phase2FailBound_le_inv_two_pow {m k b s : ℕ} (hm : m ≤ 2 ^ b) (hk : 2 * b + s ≤ k) :
    phase2FailBound m k ≤ (2 : ℝ≥0)⁻¹ ^ s := by
  have hpos : (0 : ℝ≥0) < ((2 * k).choose k : ℝ≥0) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hprod : m * (m - 1) * 2 ^ s ≤ (2 * k).choose k := by
    calc
      m * (m - 1) * 2 ^ s ≤ (2 ^ b * 2 ^ b) * 2 ^ s :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hm ((Nat.sub_le m 1).trans hm))
      _ = 2 ^ (2 * b + s) := by ring
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      _ ≤ (2 * k).choose k := two_pow_le_centralBinom k
  have hcast : ((m * (m - 1) : ℕ) : ℝ≥0) ≤ (2 : ℝ≥0)⁻¹ ^ s * ((2 * k).choose k : ℝ≥0) := by
    rw [inv_pow, mul_comm ((2 : ℝ≥0) ^ s)⁻¹, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hnat : ((m * (m - 1) * 2 ^ s : ℕ) : ℝ≥0) ≤ ((2 * k).choose k : ℝ≥0) :=
      Nat.cast_le.mpr hprod
    simpa [Nat.cast_mul, Nat.cast_pow] using hnat
  rw [phase2FailBound, mul_inv_le_iff₀ hpos]
  simpa [mul_comm] using hcast

/-- Asymptotic `Negligible` recovery for `phase2FailBound` under exponentially scaled `k`. -/
theorem negligible_phase2FailBound {m k b : ℕ → ℕ}
    (hreg : ∀ᶠ sec in Filter.atTop, m sec ≤ 2 ^ b sec ∧ 2 * b sec + sec ≤ k sec) :
    Negligible (fun sec => phase2FailBound (m sec) (k sec)) := by
  rw [Filter.eventually_atTop] at hreg
  obtain ⟨N, hN⟩ := hreg
  have hf : Negligible fun sec => if sec < N then 0 else phase2FailBound (m sec) (k sec) := by
    have hle : ∀ sec, (if sec < N then 0 else phase2FailBound (m sec) (k sec)) ≤
        (2 : ℝ≥0)⁻¹ ^ sec := by
      intro sec
      split_ifs with hlt
      · exact zero_le
      · exact phase2FailBound_le_inv_two_pow (hN sec (Nat.le_of_not_lt hlt)).1
          (hN sec (Nat.le_of_not_lt hlt)).2
    negligible using hle
  intro c
  refine (hf c).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop N] with sec hsec
  simp [Nat.not_lt.mpr hsec]

/-- Boolean game measuring whether Phase-2 verification (`PrivateVerificationConsistent`) fails on
`H` under uniformly random `Challenges n k`. -/
@[expose] noncomputable def privateVerifFailGame {F : Type} [Field F] {n k : ℕ}
    (H : Finset (Fin n)) (d : DealerStrategy F n k) : Game :=
  open Classical in
  (PMF.uniformOfFintype (Challenges n k)).map fun D =>
    decide (¬ PrivateVerificationConsistent d D H)

/-- Pointwise Phase-2 failure bound in `Game.succProbability`. -/
theorem succProbability_privateVerifFailGame_le {F : Type} [Field F] {n k : ℕ}
    (H : Finset (Fin n)) (d : DealerStrategy F n k) :
    Game.succProbability (privateVerifFailGame H d) ≤ phase2FailBound H.card k := by
  classical
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, coe_phase2FailBound,
    privateVerifFailGame, pmf_apply_true_eq, PMF.toOuterMeasure_map_apply]
  simpa [Set.preimage, decide_eq_true_eq] using
    toOuterMeasure_not_privateVerificationConsistent_le d H

/-- Concrete `Game.SuccWithin` security bound for Phase-2 private verification consistency. -/
theorem privateVerifFail_succWithin {F : Type} [Field F] {Res : Type*}
    (n k : ℕ → ℕ) (H : ∀ sec, Finset (Fin (n sec)))
    (Within : ℕ → Res → (∀ sec, DealerStrategy F (n sec) (k sec)) → Prop) :
    Game.SuccWithin (fun d sec => privateVerifFailGame (H sec) (d sec)) Within
      (fun sec _ => phase2FailBound (H sec).card (k sec)) :=
  fun sec _ d _ => succProbability_privateVerifFailGame_le (H sec) (d sec)

/-- Corrupt-dealer strategy bundled with its honest-party Phase-2 execution invariant
(`HonestPhase2`). -/
structure CorruptDealerStrategy (F : Type) [Field F] (n k : ℕ) (H : Finset (Fin n)) where
  /-- Dealer strategy fixing pieces, masks, check vectors, and Phase-2 replies. -/
  dealer : DealerStrategy F n k
  /-- Phase-2 disclosure outcome produced by parties in `H`. -/
  outcome : Challenges n k → Phase2Outcome F n
  /-- Honest parties follow Phase-2 verification before emitting disclosure requests. -/
  honestPhase2 : ∀ D, HonestPhase2 dealer D H (outcome D)

/-- Boolean game measuring whether a corrupt dealer cheats in Phase 3: avoids `Disqualified` for
some honest Phase-3 transcript whose broadcast polynomial fails `DefinesSecret` on the committed
pieces. -/
@[expose] noncomputable def corruptDealerCheatGame {F : Type} [Field F] [DecidableEq F] {n k : ℕ}
    (evalPt : Fin n → F) (t : ℕ) (H : Finset (Fin n))
    (adv : CorruptDealerStrategy F n k H) : Game :=
  open Classical in
  (PMF.uniformOfFintype (Challenges n k)).map fun D =>
    decide (∃ rev : RevealInput F n k,
      HonestPhase3 adv.dealer D H (adv.outcome D) rev ∧
      ¬ Disqualified evalPt t adv.dealer D H (adv.outcome D) rev ∧
      ¬ DefinesSecret evalPt t H (committedPieceVal adv.dealer (adv.outcome D)) (rev.poly.eval 0))

/-- Pointwise Phase-3 corrupt-dealer cheating bound in `Game.succProbability` when `t + 1 ≤ |H|`
and evaluation points on `H` are distinct. -/
theorem succProbability_corruptDealerCheatGame_le {F : Type} [Field F] [DecidableEq F] {n t k : ℕ}
    (evalPt : Fin n → F) (H : Finset (Fin n)) (hH : t + 1 ≤ H.card) (hinj : Set.InjOn evalPt H)
    (adv : CorruptDealerStrategy F n k H) :
    Game.succProbability (corruptDealerCheatGame evalPt t H adv) ≤ phase2FailBound H.card k := by
  classical
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, coe_phase2FailBound,
    corruptDealerCheatGame, pmf_apply_true_eq, PMF.toOuterMeasure_map_apply]
  simpa [Set.preimage, decide_eq_true_eq] using
    toOuterMeasure_corruptDealer_cheat_le evalPt adv.dealer H adv.outcome hH hinj adv.honestPhase2

/-- Concrete `Game.SuccWithin` security bound for Phase-3 corrupt-dealer non-cheating. -/
theorem corruptDealerCheat_succWithin {F : Type} [Field F] [DecidableEq F] {Res : Type*}
    (n t k : ℕ → ℕ) (evalPt : ∀ sec, Fin (n sec) → F) (H : ∀ sec, Finset (Fin (n sec)))
    (hH : ∀ sec, t sec + 1 ≤ (H sec).card) (hinj : ∀ sec, Set.InjOn (evalPt sec) (H sec))
    (Within : ℕ → Res → (∀ sec, CorruptDealerStrategy F (n sec) (k sec) (H sec)) → Prop) :
    Game.SuccWithin (fun adv sec => corruptDealerCheatGame (evalPt sec) (t sec) (H sec) (adv sec))
      Within (fun sec _ => phase2FailBound (H sec).card (k sec)) :=
  fun sec _ adv _ =>
    succProbability_corruptDealerCheatGame_le (evalPt sec) (H sec) (hH sec) (hinj sec) (adv sec)

/-! ### 2. Honest-dealer completeness and multi-pair `CutChoose` unforgeability -/

/-- Honest-dealer multi-pair `CutChoose` forgery bound `c * m * k / (q - 1)` in `ℝ≥0`, where
`c = |Hᶜ|`, `m = |H|`, `k` is the cut-and-choose parameter, and `q = |F|`. -/
@[expose] noncomputable def honestDealerForgeBound (c m k q : ℕ) : ℝ≥0 :=
  ((c * m * k : ℕ) : ℝ≥0) * ((q - 1 : ℕ) : ℝ≥0)⁻¹

private theorem coe_honestDealerForgeBound {F : Type} [Field F] [Fintype F] (c m k : ℕ) :
    (honestDealerForgeBound c m k (Fintype.card F) : ℝ≥0∞) =
      ((c * m * k : ℕ) : ℝ≥0∞) * ((Fintype.card F - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hgt : 1 < Fintype.card F := Fintype.one_lt_card
  have hne : Fintype.card F - 1 ≠ 0 := by omega
  simp only [honestDealerForgeBound, ENNReal.coe_mul, ENNReal.coe_inv (Nat.cast_ne_zero.mpr hne),
    ENNReal.coe_natCast]

/-- Non-trivial (`< 1`) threshold for `honestDealerForgeBound`. -/
theorem honestDealerForgeBound_lt_one {F : Type} [Field F] [Fintype F] {c m k : ℕ}
    (hlt : c * m * k < Fintype.card F - 1) :
    honestDealerForgeBound c m k (Fintype.card F) < 1 := by
  have hgt : 1 < Fintype.card F := Fintype.one_lt_card
  have hpos : (0 : ℝ≥0) < ((Fintype.card F - 1 : ℕ) : ℝ≥0) :=
    Nat.cast_pos.mpr (by omega)
  rw [honestDealerForgeBound, mul_inv_lt_iff₀ hpos, one_mul]
  exact Nat.cast_lt.mpr hlt

/-- Exponential `2⁻¹ ^ s` slack bound for `honestDealerForgeBound` when
`c * m * k * 2 ^ s ≤ |F| - 1`. -/
theorem honestDealerForgeBound_le_inv_two_pow {F : Type} [Field F] [Fintype F] {c m k s : ℕ}
    (hq : c * m * k * 2 ^ s ≤ Fintype.card F - 1) :
    honestDealerForgeBound c m k (Fintype.card F) ≤ (2 : ℝ≥0)⁻¹ ^ s := by
  have hgt : 1 < Fintype.card F := Fintype.one_lt_card
  have hpos : (0 : ℝ≥0) < ((Fintype.card F - 1 : ℕ) : ℝ≥0) :=
    Nat.cast_pos.mpr (by omega)
  have hcast : ((c * m * k : ℕ) : ℝ≥0) ≤
      (2 : ℝ≥0)⁻¹ ^ s * ((Fintype.card F - 1 : ℕ) : ℝ≥0) := by
    rw [inv_pow, mul_comm ((2 : ℝ≥0) ^ s)⁻¹, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hnat : ((c * m * k * 2 ^ s : ℕ) : ℝ≥0) ≤ ((Fintype.card F - 1 : ℕ) : ℝ≥0) :=
      Nat.cast_le.mpr hq
    simpa [Nat.cast_mul, Nat.cast_pow] using hnat
  rw [honestDealerForgeBound, mul_inv_le_iff₀ hpos]
  simpa [mul_comm] using hcast

/-- Bundle of honest dealer strategy, Phase-2 outcome, and Phase-3 reveal transcript for a
fixed challenge vector. -/
structure HonestExecution (F : Type) [Field F] (n k : ℕ) where
  /-- Honest dealer strategy fixing pieces, masks, check vectors, and Phase-2 replies. -/
  dealer : DealerStrategy F n k
  /-- Phase-2 disclosure outcome produced by parties in `H`. -/
  outcome : Phase2Outcome F n
  /-- Phase-3 reveal transcript broadcast by parties. -/
  reveal : RevealInput F n k

/-- Deterministic honest-dealer completeness under no forgery: if `|Hᶜ| ≤ t`, the secret polynomial
has degree `≤ t`, honest pieces/exposures/Phase-3 messages match `reveal.poly`, and no unrequested
corrupt-to-honest pair passes `RecvAcceptsMsg` with a wrong value, then `Disqualified` occurs with
`Game.succProbability = 0` (`Game.SuccWithin ... 0`). -/
theorem honestDealer_noForge_succWithin {F : Type} [Field F] [DecidableEq F] {Res : Type*}
    {n t k : ℕ} {evalPt : Fin n → F} {H : Finset (Fin n)} (hcorrupt : Hᶜ.card ≤ t)
    (Within : ℕ → Res → (Challenges n k → HonestExecution F n k) → Prop)
    (hhonest : ∀ sec r exec, Within sec r exec → ∀ D,
      (exec D).reveal.poly.natDegree ≤ t ∧
      (∀ i ∈ H, (exec D).dealer.piece i = (exec D).reveal.poly.eval (evalPt i)) ∧
      (∀ i, (exec D).outcome.requested i = true →
        (exec D).outcome.exposed i = some ((exec D).reveal.poly.eval (evalPt i))) ∧
      HonestPhase3 (exec D).dealer D H (exec D).outcome (exec D).reveal ∧
      (∀ j ∈ H, ∀ i ∉ H, (exec D).outcome.requested i = false →
        ((exec D).dealer.reply D i j).RecvAcceptsMsg ((exec D).reveal.msg i j)
          ((exec D).dealer.checks i j) (D (i, j)).val →
        ((exec D).reveal.msg i j).val = (exec D).reveal.poly.eval (evalPt i))) :
    Game.SuccWithin (fun exec _ => (PMF.uniformOfFintype (Challenges n k)).map fun D =>
        decide (Disqualified evalPt t (exec D).dealer D H (exec D).outcome (exec D).reveal))
      Within (fun _ _ => 0) := by
  intro sec r exec hw
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, ENNReal.coe_zero,
    pmf_apply_true_eq, PMF.toOuterMeasure_map_apply]
  have hempty : (fun D => decide
      (Disqualified evalPt t (exec D).dealer D H (exec D).outcome (exec D).reveal)) ⁻¹' {true} =
      ∅ := by
    ext D
    simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq, Set.mem_empty_iff_false,
      iff_false]
    have hD := hhonest sec r exec hw D
    exact honestDealer_not_disqualified_of_noForge hcorrupt hD.1 hD.2.1 hD.2.2.1 hD.2.2.2.1
      hD.2.2.2.2
  simp [hempty]

/-- Per-pair raw honest-dealer randomness `(masks, keys)` for `icBatchGen`. -/
abbrev PairICSecret (F : Type) [Field F] (k : ℕ) :=
  (Fin (2 * k) → F) × (Fin (2 * k) → Fˣ)

/-- Construct the `2 * k` IC check vectors `(b_r, s + y_r * b_r)` from secret piece `s` and raw
randomness `mb`. -/
@[expose] def mkPairChecks {F : Type} [Field F] {k : ℕ} (s : F) (mb : PairICSecret F k) :
    Fin (2 * k) → CheckVec F :=
  fun r => ⟨(mb.2 r : F), s + mb.1 r * (mb.2 r : F)⟩

/-- View and forging behavior of a corrupt coalition attempting to frame an honest dealer in
Phase 3: the coalition fixes honest-dealer parameters (`poly`, `requested`), corrupt votes outside
`H`, and Phase-3 messages `corruptMsg` seeing only Phase-1 batch signatures and revealed check
vectors (`CutChoose.revealed`). -/
structure HonestDealerForgeView (F : Type) [Field F] (n t k : ℕ) (evalPt : Fin n → F)
    (H : Finset (Fin n)) where
  /-- Honest dealer's secret sharing polynomial. -/
  poly : Polynomial F
  /-- Degree bound on the honest dealer's sharing polynomial. -/
  deg_le : poly.natDegree ≤ t
  /-- Honest Phase-2 disclosure requests. -/
  requested : Challenges n k → Fin n → Bool
  /-- Phase-3 messages chosen by corrupt senders given `D`, Phase-1 signatures, and revealed
  check vectors (`some` only on indices in `(D p).val`). -/
  corruptMsg : Challenges n k → (Fin n × Fin n → BatchSignature F (2 * k)) →
    (Fin n × Fin n → Fin (2 * k) → Option (CheckVec F)) → Fin n → Fin n → RevealMsg F k
  /-- Corrupt disqualification votes outside `H`. -/
  corruptVote : Challenges n k → Fin n → Bool

/-- Honest dealer strategy induced by `HonestDealerForgeView` and raw IC randomness `raw`. -/
@[expose] noncomputable def honestDealerOfRaw {F : Type} [Field F] {n t k : ℕ}
    {evalPt : Fin n → F} {H : Finset (Fin n)} (v : HonestDealerForgeView F n t k evalPt H)
    (raw : Fin n × Fin n → PairICSecret F k) : DealerStrategy F n k where
  piece i := v.poly.eval (evalPt i)
  masks i j := (raw (i, j)).1
  checks i j := mkPairChecks (v.poly.eval (evalPt i)) (raw (i, j))
  reply _ _ _ := .approve

/-- Honest Phase-2 disclosure outcome induced by `HonestDealerForgeView` and challenges `D`. -/
@[expose] def honestOutcomeOfView {F : Type} [Field F] {n t k : ℕ}
    {evalPt : Fin n → F} {H : Finset (Fin n)} (v : HonestDealerForgeView F n t k evalPt H)
    (D : Challenges n k) : Phase2Outcome F n where
  requested := v.requested D
  exposed i := some (v.poly.eval (evalPt i))

/-- Phase-3 reveal transcript induced by `HonestDealerForgeView`, challenges `D`, and raw IC
randomness `raw`. -/
@[expose] noncomputable def honestRevealOfRaw {F : Type} [Field F] {n t k : ℕ}
    {evalPt : Fin n → F} {H : Finset (Fin n)} (v : HonestDealerForgeView F n t k evalPt H)
    (D : Challenges n k) (raw : Fin n × Fin n → PairICSecret F k) : RevealInput F n k :=
  let d := honestDealerOfRaw v raw
  let sigs : Fin n × Fin n → BatchSignature F (2 * k) := fun (i, j) =>
    ⟨v.poly.eval (evalPt i), (raw (i, j)).1⟩
  let revChecks : Fin n × Fin n → Fin (2 * k) → Option (CheckVec F) := fun p =>
    CutChoose.revealed (mkPairChecks (v.poly.eval (evalPt p.1)) (raw p)) (D p).val
  { poly := v.poly
    msg := fun i j =>
      if i ∈ H then honestRevealMsg d D i j
      else v.corruptMsg D sigs revChecks i j
    corruptVote := v.corruptVote D }

/-- Honest-dealer Phase 1–3 experiment: samples per-pair `icBatchGen` keys/masks `raw` and
uniform `Challenges n k`, executes `v`, and returns `true` iff the honest dealer is
`Disqualified`. -/
@[expose] noncomputable def honestDealerDisqualifyGame {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {n t k : ℕ} (evalPt : Fin n → F) (H : Finset (Fin n))
    (v : HonestDealerForgeView F n t k evalPt H) : Game :=
  (PMF.uniformOfFintype (Fin n × Fin n → PairICSecret F k)).bind fun raw =>
    (PMF.uniformOfFintype (Challenges n k)).bind fun D =>
      PMF.pure (decide (Disqualified evalPt t (honestDealerOfRaw v raw) D H
        (honestOutcomeOfView v D) (honestRevealOfRaw v D raw)))

private def pairForgerOfView {F : Type} [Field F] {n t k : ℕ}
    {evalPt : Fin n → F} {H : Finset (Fin n)} (v : HonestDealerForgeView F n t k evalPt H)
    (D : Challenges n k) (raw : Fin n × Fin n → PairICSecret F k)
    (p0 : Fin n × Fin n) : CutChoose.Forger F k where
  challenge _ := D p0
  forge sig revC :=
    let sigs0 : Fin n × Fin n → BatchSignature F (2 * k) := fun (i, j) =>
      ⟨v.poly.eval (evalPt i), (raw (i, j)).1⟩
    let rev0 : Fin n × Fin n → Fin (2 * k) → Option (CheckVec F) := fun p =>
      CutChoose.revealed (mkPairChecks (v.poly.eval (evalPt p.1)) (raw p)) (D p).val
    let msg := v.corruptMsg D (Function.update sigs0 p0 sig)
      (Function.update rev0 p0 revC) p0.1 p0.2
    ⟨msg.val, msg.masks⟩

private theorem probComp_eval_pairForger_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n t k : ℕ} {evalPt : Fin n → F} {H : Finset (Fin n)}
    (v : HonestDealerForgeView F n t k evalPt H) (D : Challenges n k)
    (raw : Fin n × Fin n → PairICSecret F k) (p0 : Fin n × Fin n) :
    (PMF.uniformOfFintype (PairICSecret F k)).toOuterMeasure
        {mb : PairICSecret F k |
          let raw' := Function.update raw p0 mb
          let rev := honestRevealOfRaw v D raw'
          p0.1 ∉ H ∧
            CutChoose.RecvAccepts ⟨(rev.msg p0.1 p0.2).val, (rev.msg p0.1 p0.2).masks⟩
              ((honestDealerOfRaw v raw').checks p0.1 p0.2) (D p0).val ∧
            (rev.msg p0.1 p0.2).val ≠ v.poly.eval (evalPt p0.1)} ≤
      (ProbComp.eval (cutChooseForgeGame (v.poly.eval (evalPt p0.1))
        (pairForgerOfView v D raw p0))) true := by
  by_cases hi : p0.1 ∈ H
  · have hempty : {mb : PairICSecret F k |
        let rev := honestRevealOfRaw v D (Function.update raw p0 mb)
        p0.1 ∉ H ∧ CutChoose.RecvAccepts ⟨(rev.msg p0.1 p0.2).val, (rev.msg p0.1 p0.2).masks⟩
          ((honestDealerOfRaw v (Function.update raw p0 mb)).checks p0.1 p0.2) (D p0).val ∧
        (rev.msg p0.1 p0.2).val ≠ v.poly.eval (evalPt p0.1)} = ∅ := by
      ext mb
      simp [hi]
    simp [hempty]
  · simp only [cutChooseForgeGame, icBatchGen, bind_assoc, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    let S : Set (PairICSecret F k) := {mb |
      let rev := honestRevealOfRaw v D (Function.update raw p0 mb)
      p0.1 ∉ H ∧ CutChoose.RecvAccepts ⟨(rev.msg p0.1 p0.2).val, (rev.msg p0.1 p0.2).masks⟩
        ((honestDealerOfRaw v (Function.update raw p0 mb)).checks p0.1 p0.2) (D p0).val ∧
      (rev.msg p0.1 p0.2).val ≠ v.poly.eval (evalPt p0.1)}
    let forg := pairForgerOfView v D raw p0
    let val0 := v.poly.eval (evalPt p0.1)
    let fD : (Fin (2 * k) → F) → (Fin (2 * k) → Fˣ) → Bool := fun m b =>
      let checks : Fin (2 * k) → CheckVec F := fun j => ⟨(b j : F), val0 + m j * (b j : F)⟩
      let res := forg.forge ⟨val0, m⟩ (CutChoose.revealed checks (forg.challenge ⟨val0, m⟩).val)
      decide (res.val ≠ val0 ∧ CutChoose.RecvAccepts res checks (forg.challenge ⟨val0, m⟩).val)
    have hupd (m : Fin (2 * k) → F) (b : Fin (2 * k) → Fˣ) :
        (fun (p : Fin n × Fin n) =>
          ⟨v.poly.eval (evalPt p.1), ((Function.update raw p0 (m, b)) p).1⟩ :
            Fin n × Fin n → BatchSignature F (2 * k)) =
          Function.update (fun p => ⟨v.poly.eval (evalPt p.1), (raw p).1⟩) p0 ⟨val0, m⟩ := by
      funext p
      by_cases hp : p = p0 <;> simp [hp, val0]
    have hrev (m : Fin (2 * k) → F) (b : Fin (2 * k) → Fˣ) :
        (fun p => CutChoose.revealed
          (mkPairChecks (v.poly.eval (evalPt p.1)) ((Function.update raw p0 (m, b)) p))
            (D p).val) =
          Function.update (fun p => CutChoose.revealed
            (mkPairChecks (v.poly.eval (evalPt p.1)) (raw p)) (D p).val) p0
            (CutChoose.revealed (mkPairChecks val0 (m, b)) (D p0).val) := by
      funext p
      by_cases hp : p = p0 <;> simp [hp, val0]
    have hpt (m : Fin (2 * k) → F) (b : Fin (2 * k) → Fˣ) : fD m b = true ↔ (m, b) ∈ S := by
      simp only [fD, forg, val0, S, Set.mem_ofPred_eq, hi, not_false_eq_true, true_and,
        honestRevealOfRaw, ↓reduceIte, hupd m b, hrev m b, pairForgerOfView, honestDealerOfRaw,
        Function.update_self, decide_eq_true_eq]
      tauto
    have hcard_pos_F : (Fintype.card (Fin (2 * k) → F) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [PMF.toOuterMeasure_apply, tsum_fintype, Fintype.sum_prod_type, PMF.bind_apply, tsum_fintype]
    refine le_of_eq (Finset.sum_congr rfl fun m _ => ?_)
    rw [PMF.bind_apply, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Set.indicator_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_prod,
      Nat.cast_mul, ENNReal.mul_inv (Or.inl hcard_pos_F) (Or.inl (ENNReal.natCast_ne_top _))]
    by_cases hb : fD m b = true
    · have hmem : (m, b) ∈ S := (hpt m b).mp hb
      dsimp only [fD, forg, val0] at hb
      dsimp only [S] at hmem
      simp [hb, hmem]
    · have hnot : (m, b) ∉ S := fun h => hb ((hpt m b).mpr h)
      dsimp only [fD, forg, val0] at hb
      dsimp only [S] at hnot
      simp [hb, hnot]

private theorem outerMeasure_honestDealer_disqualify_fixedD_le {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {n t k : ℕ} {evalPt : Fin n → F} {H : Finset (Fin n)}
    (hcorrupt : Hᶜ.card ≤ t) (v : HonestDealerForgeView F n t k evalPt H)
    (D : Challenges n k) :
    (PMF.uniformOfFintype (Fin n × Fin n → PairICSecret F k)).toOuterMeasure
        {raw | Disqualified evalPt t (honestDealerOfRaw v raw) D H
          (honestOutcomeOfView v D) (honestRevealOfRaw v D raw)} ≤
      ((Hᶜ.card * H.card * k : ℕ) : ℝ≥0∞) * ((Fintype.card F - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  let bad (p : Fin n × Fin n) : Set (Fin n × Fin n → PairICSecret F k) :=
    {raw | p.1 ∉ H ∧ CutChoose.RecvAccepts
      ⟨((honestRevealOfRaw v D raw).msg p.1 p.2).val,
        ((honestRevealOfRaw v D raw).msg p.1 p.2).masks⟩
      ((honestDealerOfRaw v raw).checks p.1 p.2) (D p).val ∧
      ((honestRevealOfRaw v D raw).msg p.1 p.2).val ≠ v.poly.eval (evalPt p.1)}
  have hsub : {raw | Disqualified evalPt t (honestDealerOfRaw v raw) D H
      (honestOutcomeOfView v D) (honestRevealOfRaw v D raw)} ⊆ ⋃ p ∈ Hᶜ ×ˢ H, bad p := by
    intro raw hdisq; rw [Set.mem_ofPred_eq] at hdisq; by_contra hnone
    exact (honestDealer_not_disqualified_of_noForge hcorrupt v.deg_le (fun _ _ => rfl)
      (fun _ _ => rfl) (fun i hi _ j hj _ => by simp [honestRevealOfRaw, hi])
      fun j hj i hi _ hacc => by
        by_contra hne; apply hnone
        refine Set.mem_biUnion (x := (i, j))
          (Finset.mem_product.mpr ⟨Finset.mem_compl.mpr hi, hj⟩) ⟨hi, ?_, ?_⟩
        · simpa [honestDealerOfRaw, DealerReply.RecvAcceptsMsg] using hacc
        · simpa [honestRevealOfRaw] using hne) hdisq
  refine ((PMF.uniformOfFintype _).toOuterMeasure.mono hsub).trans ?_
  refine (MeasureTheory.measure_biUnion_finset_le
    (μ := (PMF.uniformOfFintype (Fin n × Fin n → PairICSecret F k)).toOuterMeasure)
    (Hᶜ ×ˢ H) bad).trans ?_
  have hpair : ∀ p ∈ Hᶜ ×ˢ H,
      (PMF.uniformOfFintype (Fin n × Fin n → PairICSecret F k)).toOuterMeasure (bad p) ≤
        (k : ℝ≥0∞) * ((Fintype.card F - 1 : ℕ) : ℝ≥0∞)⁻¹ := fun p _ =>
    PMF.toOuterMeasure_uniformOfFintype_pi_le_of_update p (bad p) fun raw =>
      (probComp_eval_pairForger_eq v D raw p).trans
        (eval_cutChooseForgeGame_le (v.poly.eval (evalPt p.1)) (pairForgerOfView v D raw p))
  refine (Finset.sum_le_sum hpair).trans ?_
  simp only [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul, mul_assoc, le_refl]

/-- Pointwise multi-pair `CutChoose` unforgeability reduction for `honestDealerDisqualifyGame`:
an honest dealer is disqualified with probability at most `|Hᶜ| * |H| * k / (|F| - 1)`. -/
theorem succProbability_honestDealerDisqualifyGame_le {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {n t k : ℕ} {evalPt : Fin n → F} {H : Finset (Fin n)}
    (hcorrupt : Hᶜ.card ≤ t) (v : HonestDealerForgeView F n t k evalPt H) :
    Game.succProbability (honestDealerDisqualifyGame evalPt H v) ≤
      honestDealerForgeBound Hᶜ.card H.card k (Fintype.card F) := by
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, coe_honestDealerForgeBound,
    honestDealerDisqualifyGame, PMF.bind_comm, PMF.bind_apply]
  refine (tsum_le_tsum (g := fun D => (PMF.uniformOfFintype (Challenges n k)) D *
      (((Hᶜ.card * H.card * k : ℕ) : ℝ≥0∞) * ((Fintype.card F - 1 : ℕ) : ℝ≥0∞)⁻¹))
    fun D => ?_).trans_eq (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  dsimp only; gcongr
  have hbind : ((PMF.uniformOfFintype (Fin n × Fin n → PairICSecret F k)).bind fun raw =>
      PMF.pure (decide (Disqualified evalPt t (honestDealerOfRaw v raw) D H
        (honestOutcomeOfView v D) (honestRevealOfRaw v D raw)))) true =
      (PMF.uniformOfFintype (Fin n × Fin n → PairICSecret F k)).toOuterMeasure
        {raw | Disqualified evalPt t (honestDealerOfRaw v raw) D H
          (honestOutcomeOfView v D) (honestRevealOfRaw v D raw)} := by
    rw [PMF.bind_apply, PMF.toOuterMeasure_apply]; congr 1 with raw
    by_cases h : Disqualified evalPt t (honestDealerOfRaw v raw) D H
        (honestOutcomeOfView v D) (honestRevealOfRaw v D raw) <;> simp [h, PMF.pure_apply]
  exact hbind ▸ outerMeasure_honestDealer_disqualify_fixedD_le hcorrupt v D

/-- Concrete `Game.SuccWithin` unforgeability reduction for honest-dealer non-disqualification. -/
theorem honestDealerDisqualify_succWithin {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {Res : Type*} (n t k : ℕ → ℕ) (evalPt : ∀ sec, Fin (n sec) → F)
    (H : ∀ sec, Finset (Fin (n sec))) (hcorrupt : ∀ sec, (H sec)ᶜ.card ≤ t sec)
    (Within : ℕ → Res →
      (∀ sec, HonestDealerForgeView F (n sec) (t sec) (k sec) (evalPt sec) (H sec)) → Prop) :
    Game.SuccWithin (fun v sec => honestDealerDisqualifyGame (evalPt sec) (H sec) (v sec)) Within
      (fun sec _ => honestDealerForgeBound (H sec)ᶜ.card (H sec).card (k sec) (Fintype.card F)) :=
  fun sec _ v _ => succProbability_honestDealerDisqualifyGame_le (hcorrupt sec) (v sec)

/-! ### 3. Total-variation (`CloseTo`) stability under imperfect challenges -/

/-- Replacing uniform `Challenges n k` by any `δ`-close distribution `μ` adds at most `δ` to the
`privateVerifFailGame` failure probability. -/
theorem succProbability_privateVerifFail_noisy_le {F : Type} [Field F] {n k : ℕ}
    (H : Finset (Fin n)) (d : DealerStrategy F n k) {μ : PMF (Challenges n k)} {δ : ℝ≥0}
    (hclose : CloseTo μ (PMF.uniformOfFintype (Challenges n k)) δ) :
    Game.succProbability (by
      classical
      exact μ.map fun D => decide (¬ PrivateVerificationConsistent d D H)) ≤
      phase2FailBound H.card k + δ := by
  classical
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, ENNReal.coe_add,
    pmf_apply_true_eq, PMF.toOuterMeasure_map_apply]
  have h1 := hclose {D | ¬ PrivateVerificationConsistent d D H}
  have h2 := succProbability_privateVerifFailGame_le H d
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, privateVerifFailGame,
    pmf_apply_true_eq, PMF.toOuterMeasure_map_apply] at h2
  have hpre : (fun D => decide (¬ PrivateVerificationConsistent d D H)) ⁻¹' {true} =
      {D | ¬ PrivateVerificationConsistent d D H} := by
    ext D; simp
  rw [hpre] at h2 ⊢
  exact h1.trans (add_le_add h2 le_rfl)

/-- Concrete `Game.SuccWithin` stability of Phase-2 verification consistency under `δ`-close
verification challenges. -/
theorem privateVerifFail_noisy_succWithin {F : Type} [Field F] {Res : Type*}
    (n k : ℕ → ℕ) (H : ∀ sec, Finset (Fin (n sec))) (μ : ∀ sec, PMF (Challenges (n sec) (k sec)))
    (δ : ℕ → ℝ≥0) (hclose : ∀ sec, CloseTo (μ sec) (PMF.uniformOfFintype _) (δ sec))
    (Within : ℕ → Res → (∀ sec, DealerStrategy F (n sec) (k sec)) → Prop) :
    Game.SuccWithin (fun d sec => by
        classical
        exact (μ sec).map fun D => decide (¬ PrivateVerificationConsistent (d sec) D (H sec)))
      Within (fun sec _ => phase2FailBound (H sec).card (k sec) + δ sec) :=
  fun sec _ d _ => succProbability_privateVerifFail_noisy_le (H sec) (d sec) (hclose sec)

/-- Replacing uniform `Challenges n k` by any `δ`-close distribution `μ` adds at most `δ` to the
`corruptDealerCheatGame` cheating probability. -/
theorem succProbability_corruptDealerCheat_noisy_le {F : Type} [Field F] [DecidableEq F]
    {n t k : ℕ} (evalPt : Fin n → F) (H : Finset (Fin n)) (hH : t + 1 ≤ H.card)
    (hinj : Set.InjOn evalPt H) (adv : CorruptDealerStrategy F n k H)
    {μ : PMF (Challenges n k)} {δ : ℝ≥0}
    (hclose : CloseTo μ (PMF.uniformOfFintype (Challenges n k)) δ) :
    Game.succProbability (by
      classical
      exact μ.map fun D => decide (∃ rev : RevealInput F n k,
        HonestPhase3 adv.dealer D H (adv.outcome D) rev ∧
        ¬ Disqualified evalPt t adv.dealer D H (adv.outcome D) rev ∧
        ¬ DefinesSecret evalPt t H (committedPieceVal adv.dealer (adv.outcome D))
          (rev.poly.eval 0))) ≤ phase2FailBound H.card k + δ := by
  classical
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, ENNReal.coe_add,
    pmf_apply_true_eq, PMF.toOuterMeasure_map_apply]
  let E : Set (Challenges n k) := {D | ∃ rev : RevealInput F n k,
    HonestPhase3 adv.dealer D H (adv.outcome D) rev ∧
    ¬ Disqualified evalPt t adv.dealer D H (adv.outcome D) rev ∧
    ¬ DefinesSecret evalPt t H (committedPieceVal adv.dealer (adv.outcome D)) (rev.poly.eval 0)}
  have hpre : (fun D => decide (D ∈ E)) ⁻¹' {true} = E := by ext D; simp
  have h1 := hclose E
  have h2 := succProbability_corruptDealerCheatGame_le evalPt H hH hinj adv
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, corruptDealerCheatGame,
    pmf_apply_true_eq, PMF.toOuterMeasure_map_apply] at h2
  change μ.toOuterMeasure ((fun D => decide (D ∈ E)) ⁻¹' {true}) ≤ _
  change (PMF.uniformOfFintype _).toOuterMeasure ((fun D => decide (D ∈ E)) ⁻¹' {true}) ≤ _ at h2
  rw [hpre] at h2 ⊢
  exact h1.trans (add_le_add h2 le_rfl)

/-- Concrete `Game.SuccWithin` stability of Phase-3 corrupt-dealer non-cheating under `δ`-close
verification challenges. -/
theorem corruptDealerCheat_noisy_succWithin {F : Type} [Field F] [DecidableEq F] {Res : Type*}
    (n t k : ℕ → ℕ) (evalPt : ∀ sec, Fin (n sec) → F) (H : ∀ sec, Finset (Fin (n sec)))
    (hH : ∀ sec, t sec + 1 ≤ (H sec).card) (hinj : ∀ sec, Set.InjOn (evalPt sec) (H sec))
    (μ : ∀ sec, PMF (Challenges (n sec) (k sec))) (δ : ℕ → ℝ≥0)
    (hclose : ∀ sec, CloseTo (μ sec) (PMF.uniformOfFintype _) (δ sec))
    (Within : ℕ → Res → (∀ sec, CorruptDealerStrategy F (n sec) (k sec) (H sec)) → Prop) :
    Game.SuccWithin (fun adv sec => by
      classical
      exact (μ sec).map fun D => decide (∃ rev : RevealInput F (n sec) (k sec),
        HonestPhase3 (adv sec).dealer D (H sec) ((adv sec).outcome D) rev ∧
        ¬ Disqualified (evalPt sec) (t sec) (adv sec).dealer D (H sec) ((adv sec).outcome D) rev ∧
        ¬ DefinesSecret (evalPt sec) (t sec) (H sec)
          (committedPieceVal (adv sec).dealer ((adv sec).outcome D)) (rev.poly.eval 0)))
      Within (fun sec _ => phase2FailBound (H sec).card (k sec) + δ sec) :=
  fun sec _ adv _ =>
    succProbability_corruptDealerCheat_noisy_le (evalPt sec) (H sec) (hH sec) (hinj sec)
      (adv sec) (hclose sec)

/-! ### 4. Tightness witnesses and parameter-regime break refutations -/

/-- Canonical `k`-element subset `{r | r.val < k}` of `Fin (2 * k)`. -/
@[expose] def halfIdx (k : ℕ) : Finset (Fin (2 * k)) :=
  Finset.univ.filter fun r => r.val < k

theorem card_halfIdx (k : ℕ) : (halfIdx k).card = k := by
  have heq : halfIdx k = Finset.univ.image (Fin.castLE (by omega : k ≤ 2 * k)) := by
    ext ⟨r, hr⟩
    simp only [halfIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hlt
      exact ⟨⟨r, hlt⟩, Fin.ext rfl⟩
    · rintro ⟨⟨j, hj⟩, he⟩
      have : j = r := congrArg Fin.val he
      omega
  rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_fin]

/-- Canonical balanced challenge choosing the first `k` indices `{r | r.val < k}`. -/
@[expose] def halfChallenge (k : ℕ) : CutChoose.Challenge k :=
  ⟨halfIdx k, card_halfIdx k⟩

/-- Explicit general-`k` dealer passing on `(i₀, j₀)` only for the `k` indices `r < k` (`0` vs `1`)
while passing everywhere else, achieving exact cheating probability `1 / (2 * k).choose k`. -/
@[expose] def halfCheckDealer (F : Type) [Field F] {n k : ℕ}
    (i₀ j₀ : Fin n) : DealerStrategy F n k where
  piece i := if i = i₀ then 0 else 1
  masks _ _ _ := 0
  checks i j r :=
    if i = i₀ ∧ j = j₀ then ⟨1, if r.val < k then 0 else 1⟩
    else ⟨1, if i = i₀ then 0 else 1⟩
  reply _ _ _ := .approve

private theorem halfCheck_intAndNotRecv_iff {F : Type} [Field F] {n k : ℕ}
    {i₀ j₀ : Fin n} (D : Challenges n k) :
    CutChoose.IntAccepts ⟨(halfCheckDealer F (k := k) i₀ j₀).piece i₀,
          (halfCheckDealer F (k := k) i₀ j₀).masks i₀ j₀⟩
        ((halfCheckDealer F (k := k) i₀ j₀).checks i₀ j₀) (D (i₀, j₀)).val ∧
      ¬ CutChoose.RecvAccepts
        ⟨(halfCheckDealer F (k := k) i₀ j₀).piece i₀,
          (halfCheckDealer F (k := k) i₀ j₀).masks i₀ j₀⟩
        ((halfCheckDealer F (k := k) i₀ j₀).checks i₀ j₀) (D (i₀, j₀)).val ↔
      D (i₀, j₀) = halfChallenge k := by
  classical
  rw [CutChoose.intAccepts_and_not_recvAccepts_iff]
  have hfilt : (Finset.univ.filter fun r : Fin (2 * k) =>
      ((halfCheckDealer F (k := k) i₀ j₀).checks i₀ j₀ r).Verify
        ⟨(halfCheckDealer F (k := k) i₀ j₀).piece i₀,
          (halfCheckDealer F (k := k) i₀ j₀).masks i₀ j₀ r⟩) =
      (halfChallenge k).val := by
    ext r
    simp only [halfCheckDealer, halfChallenge, halfIdx, CheckVec.Verify, Finset.mem_filter,
      Finset.mem_univ, true_and, zero_mul, add_zero, ↓reduceIte]
    by_cases hlt : r.val < k <;> simp [hlt]
  rw [hfilt]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

private theorem halfCheck_consistent_iff {F : Type} [Field F] {n k : ℕ}
    (hk : 1 ≤ k) {i₀ j₀ : Fin n} {H : Finset (Fin n)} (hi₀ : i₀ ∈ H) (hj₀ : j₀ ∈ H)
    (hne : i₀ ≠ j₀) (D : Challenges n k) :
    ¬ PrivateVerificationConsistent (halfCheckDealer F i₀ j₀) D H ↔
      D (i₀, j₀) = halfChallenge k := by
  simp only [PrivateVerificationConsistent, not_forall]
  constructor
  · rintro ⟨i, _, j, _, _, hpair⟩
    obtain ⟨hint, hnrecv⟩ := hpair
    have hij0 : i = i₀ ∧ j = j₀ := by
      by_contra hnot
      apply hnrecv
      obtain ⟨r, hr⟩ : ∃ r : Fin (2 * k), r ∉ (D (i, j)).val := by
        have hc : ((D (i, j)).valᶜ : Finset (Fin (2 * k))).Nonempty := by
          rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin, (D (i, j)).property]
          omega
        exact let ⟨r, hr⟩ := hc; ⟨r, Finset.mem_compl.mp hr⟩
      refine ⟨r, hr, ?_⟩
      simp only [halfCheckDealer, CheckVec.Verify, hnot, ↓reduceIte, zero_mul, add_zero]
    rw [hij0.1, hij0.2] at hint hnrecv
    exact (halfCheck_intAndNotRecv_iff D).mp ⟨hint, hnrecv⟩
  · intro hD
    exact ⟨i₀, hi₀, j₀, hj₀, hne, ((halfCheck_intAndNotRecv_iff D).mpr hD).1,
      ((halfCheck_intAndNotRecv_iff D).mpr hD).2⟩

private theorem prob_eq_halfChallenge {n k : ℕ} (p : Fin n × Fin n) (c : CutChoose.Challenge k) :
    (PMF.uniformOfFintype (Challenges n k)).toOuterMeasure {D | D p = c} =
      ((2 * k).choose k : ℝ≥0∞)⁻¹ := by
  have hpre : {D : Challenges n k | D p = c} = (fun D : Challenges n k => D p) ⁻¹' {c} := rfl
  rw [hpre, ← PMF.toOuterMeasure_map_apply, PMF.uniformOfFintype_pi_map_eval,
    PMF.toOuterMeasure_apply, tsum_eq_single c]
  · simp [PMF.uniformOfFintype_apply, Fintype.card_finset_len]
  · intro x hx
    simp [hx]

/-- **`k = 0` degenerate cut-and-choose break:** at `k = 0` with `2 ≤ |H|`, any approving
dealer strategy fails `PrivateVerificationConsistent` on EVERY challenge (`succProbability = 1`)
because the unrevealed index set is empty. -/
theorem privateVerifFail_kZero_break {F : Type} [Field F] {Res : Type*}
    (n : ℕ → ℕ) (i₀ j₀ : ∀ sec, Fin (n sec)) (H : ∀ sec, Finset (Fin (n sec)))
    (hi₀ : ∀ sec, i₀ sec ∈ H sec) (hj₀ : ∀ sec, j₀ sec ∈ H sec)
    (hne : ∀ sec, i₀ sec ≠ j₀ sec) (sec₀ : ℕ) (r₀ : Res)
    {ε : ℕ → Res → ℝ≥0} (hε : ε sec₀ r₀ < 1)
    (Within : ℕ → Res → (∀ sec, DealerStrategy F (n sec) 0) → Prop)
    (d₀ : ∀ sec, DealerStrategy F (n sec) 0)
    (happ : ∀ D, (d₀ sec₀).reply D (i₀ sec₀) (j₀ sec₀) = .approve)
    (hw : Within sec₀ r₀ d₀) :
    ¬ Game.SuccWithin (fun d sec => privateVerifFailGame (H sec) (d sec)) Within ε := by
  have heq : Game.succProbability (privateVerifFailGame (H sec₀) (d₀ sec₀)) = 1 := by
    classical
    rw [← ENNReal.coe_inj, Game.coe_succProbability_ennreal, ENNReal.coe_one,
      privateVerifFailGame, pmf_apply_true_eq, PMF.toOuterMeasure_map_apply]
    have huniv : (fun D : Challenges (n sec₀) 0 =>
        decide (¬ PrivateVerificationConsistent (d₀ sec₀) D (H sec₀))) ⁻¹' {true} = Set.univ := by
      ext D
      simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq, Set.mem_univ,
        iff_true]
      intro hcons
      have hrecv := hcons (i₀ sec₀) (hi₀ sec₀) (j₀ sec₀) (hj₀ sec₀) (hne sec₀) (by
        rw [happ D]
        intro r _
        exact Fin.elim0 r)
      rw [happ D, DealerReply.RecvAccepts, CutChoose.RecvAccepts] at hrecv
      obtain ⟨r, _, _⟩ := hrecv
      exact Fin.elim0 r
    convert (by
      rw [huniv, PMF.toOuterMeasure_apply, Set.indicator_univ]
      exact PMF.tsum_coe _ :
      (PMF.uniformOfFintype (Challenges (n sec₀) 0)).toOuterMeasure
        ((fun D => decide (¬ PrivateVerificationConsistent (d₀ sec₀) D (H sec₀))) ⁻¹' {true}) = 1)
  exact Game.SuccWithin.not_of_lt sec₀ r₀ _ hw (heq ▸ hε)

private theorem succProbability_eq_inv_choose_of_iff {n k : ℕ} (hk : 1 ≤ k) (i₀ j₀ : Fin n)
    (P : Challenges n k → Prop) [DecidablePred P]
    (hiff : ∀ D : Challenges n k, P D ↔ D (i₀, j₀) = halfChallenge k) :
    Game.succProbability ((PMF.uniformOfFintype (Challenges n k)).map fun D => decide (P D)) =
      ((2 * k).choose k : ℝ≥0)⁻¹ := by
  rw [← ENNReal.coe_inj, Game.coe_succProbability_ennreal, pmf_apply_true_eq,
    PMF.toOuterMeasure_map_apply,
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega))))]
  have hev : (fun D => decide (P D)) ⁻¹' {true} = {D | D (i₀, j₀) = halfChallenge k} := by
    ext D; simpa using hiff D
  rw [hev]
  exact prob_eq_halfChallenge (i₀, j₀) (halfChallenge k)

/-- Exact `1 / (2 * k).choose k` tightness for `privateVerifFailGame` on `halfCheckDealer` for
every `k ≥ 1`, refuting any `SuccWithin` bound strictly below `1 / (2 * k).choose k`. -/
theorem privateVerifFail_halfCheck_sharp {F : Type} [Field F] {Res : Type*}
    (n k : ℕ → ℕ) (i₀ j₀ : ∀ sec, Fin (n sec)) (H : ∀ sec, Finset (Fin (n sec)))
    (hi₀ : ∀ sec, i₀ sec ∈ H sec) (hj₀ : ∀ sec, j₀ sec ∈ H sec)
    (hne : ∀ sec, i₀ sec ≠ j₀ sec) (sec₀ : ℕ) (hk : 1 ≤ k sec₀) (r₀ : Res)
    {ε : ℕ → Res → ℝ≥0} (hε : ε sec₀ r₀ < ((2 * k sec₀).choose (k sec₀) : ℝ≥0)⁻¹)
    (Within : ℕ → Res → (∀ sec, DealerStrategy F (n sec) (k sec)) → Prop)
    (hw : Within sec₀ r₀ fun sec => halfCheckDealer F (i₀ sec) (j₀ sec)) :
    ¬ Game.SuccWithin (fun d sec => privateVerifFailGame (H sec) (d sec)) Within ε := by
  classical
  have heq : Game.succProbability (privateVerifFailGame (H sec₀)
      (halfCheckDealer F (k := k sec₀) (i₀ sec₀) (j₀ sec₀))) =
      ((2 * k sec₀).choose (k sec₀) : ℝ≥0)⁻¹ := by
    rw [privateVerifFailGame]
    convert succProbability_eq_inv_choose_of_iff hk (i₀ sec₀) (j₀ sec₀)
      (fun D => ¬ PrivateVerificationConsistent
        (halfCheckDealer F (k := k sec₀) (i₀ sec₀) (j₀ sec₀)) D (H sec₀))
      (halfCheck_consistent_iff hk (hi₀ sec₀) (hj₀ sec₀) (hne sec₀))
  exact Game.SuccWithin.not_of_lt sec₀ r₀ _ hw (heq ▸ hε)

/-- Two-honest-party `halfCheckDealer` strategy proving exact `1 / (2 * k).choose k` tightness
for `corruptDealerCheatGame`. -/
@[expose] noncomputable def halfCheckCorruptStrategy (F : Type) [Field F]
    {n k : ℕ} (i₀ j₀ : Fin n) (hne : i₀ ≠ j₀) :
    CorruptDealerStrategy F n k {i₀, j₀} where
  dealer := halfCheckDealer F i₀ j₀
  outcome D :=
    { requested := fun i => decide (i = i₀ ∧ D (i₀, j₀) ≠ halfChallenge k)
      exposed := fun i => some (if i = i₀ then 0 else 1) }
  honestPhase2 D i hi hreq j hj hij := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact (hij rfl).elim
    · have hD : D (i, j) = halfChallenge k := by by_contra hneD; simp [hneD] at hreq
      simp only [halfCheckDealer, DealerReply.IntSatisfied, CutChoose.IntAccepts, CheckVec.Verify,
        ↓reduceIte, zero_mul, add_zero]
      intro r hr
      have hrk : r.val < k := by
        simpa [halfChallenge, halfIdx] using (hD ▸ hr : r ∈ (halfChallenge k).val)
      simp [hrk]
    · simp [halfCheckDealer, DealerReply.IntSatisfied, CutChoose.IntAccepts, CheckVec.Verify,
        hne.symm]
    · exact (hij rfl).elim

private theorem halfCheckCorrupt_cheat_iff {F : Type} [Field F] [DecidableEq F] {n k : ℕ}
    (hk : 1 ≤ k) {i₀ j₀ : Fin n} (hne : i₀ ≠ j₀) {evalPt : Fin n → F}
    (heval0 : evalPt i₀ = 0) (heval1 : evalPt j₀ ≠ 0) (D : Challenges n k) :
    (∃ rev : RevealInput F n k,
      HonestPhase3 (halfCheckCorruptStrategy F (k := k) i₀ j₀ hne).dealer D {i₀, j₀}
        ((halfCheckCorruptStrategy F (k := k) i₀ j₀ hne).outcome D) rev ∧
      ¬ Disqualified evalPt 1 (halfCheckCorruptStrategy F (k := k) i₀ j₀ hne).dealer D {i₀, j₀}
        ((halfCheckCorruptStrategy F (k := k) i₀ j₀ hne).outcome D) rev ∧
      ¬ DefinesSecret evalPt 1 {i₀, j₀}
        (committedPieceVal (halfCheckCorruptStrategy F (k := k) i₀ j₀ hne).dealer
          ((halfCheckCorruptStrategy F (k := k) i₀ j₀ hne).outcome D)) (rev.poly.eval 0)) ↔
      D (i₀, j₀) = halfChallenge k := by
  have hinj : Set.InjOn evalPt ({i₀, j₀} : Finset (Fin n)) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
  have hH : 1 + 1 ≤ ({i₀, j₀} : Finset (Fin n)).card := by rw [Finset.card_pair hne]
  constructor
  · rintro ⟨rev, hp3, hnd, hndef⟩; by_contra hneD
    have hcons : PrivateVerificationConsistent (halfCheckDealer F i₀ j₀) D {i₀, j₀} :=
      not_not.mp ((halfCheck_consistent_iff hk (Finset.mem_insert_self i₀ {j₀})
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self j₀)) hne D).not.mpr hneD)
    exact hndef (not_disqualified_imp_definesSecret hH hinj hcons
      ((halfCheckCorruptStrategy F (k := k) i₀ j₀ hne).honestPhase2 D) hp3 hnd)
  · intro hD
    let rev : RevealInput F n k :=
      { poly := Polynomial.C 1, msg := fun i j => honestRevealMsg (halfCheckDealer F i₀ j₀) D i j
        corruptVote := fun _ => false }
    refine ⟨rev, fun _ _ _ _ _ _ => rfl, ?_, ?_⟩
    · intro hdisq
      have hsub : (Finset.univ.filter fun j => revealVote evalPt 1 (halfCheckDealer F i₀ j₀) D
          {i₀, j₀} ((halfCheckCorruptStrategy F (k := k) i₀ j₀ hne).outcome D) rev j = true) ⊆
          {i₀} := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, revealVote,
          Finset.mem_insert, Finset.mem_singleton] at hj
        split_ifs at hj with hmem
        · rcases hmem with hji | hjj
          · simp [hji]
          · exfalso; rw [hjj] at hj
            have hrk : ¬ CutChoose.RecvAccepts
                ⟨(honestRevealMsg (halfCheckDealer F i₀ j₀) D i₀ j₀).val,
                  (honestRevealMsg (halfCheckDealer F i₀ j₀) D i₀ j₀).masks⟩
                ((halfCheckDealer F i₀ j₀).checks i₀ j₀) (D (i₀, j₀)).val := by
              rintro ⟨r, hr, hv⟩
              have hnot : ¬ r.val < k := fun hlt =>
                hr (hD.symm ▸ by simp [halfChallenge, halfIdx, hlt])
              simp [halfCheckDealer, honestRevealMsg, CheckVec.Verify, hnot] at hv
            simp only [honestVote, rev, halfCheckCorruptStrategy, halfCheckDealer, honestRevealMsg,
              hne.symm, ↓reduceIte, Polynomial.natDegree_C, Nat.not_lt_zero, Polynomial.eval_C,
              decide_eq_true_eq, false_or] at hj
            rcases hj with ⟨_, hneq⟩ | ⟨i, hi, _⟩ | ⟨i, _, _, hacc, hneq⟩
            · exact hneq rfl
            · exact hi.2 hD
            · have hi0 : i = i₀ := by by_contra hi_ne; exact hneq (by simp [hi_ne])
              exact hrk (by
                simpa [hi0, DealerReply.RecvAcceptsMsg, halfCheckDealer, honestRevealMsg]
                  using hacc)
      exact Nat.not_le_of_lt (Nat.lt_succ_self 1)
        (hdisq.trans ((Finset.card_le_card hsub).trans (by simp)))
    · rw [definesSecret_iff_exists_poly]
      rintro ⟨_, _, p, _, hp0, hpi⟩
      have h0 := hpi i₀ (Finset.mem_insert_self i₀ _)
      simp only [rev, Polynomial.eval_C, heval0, committedPieceVal, committedPiece,
        halfCheckCorruptStrategy, halfCheckDealer, hD, ne_eq, not_true_eq_false, and_false,
        decide_false, Bool.false_eq_true, ↓reduceIte, Option.getD_some] at hp0 h0
      exact one_ne_zero (hp0.symm.trans h0)

/-- Exact `1 / (2 * k).choose k` tightness for `corruptDealerCheatGame` on
`halfCheckCorruptStrategy` (`t = 1`, `H = {i₀, j₀}`) for every `k ≥ 1`, refuting any `SuccWithin`
bound strictly below `1 / (2 * k).choose k`. -/
theorem corruptDealerCheat_halfCheck_sharp {F : Type} [Field F] [DecidableEq F] {Res : Type*}
    (n k : ℕ → ℕ) (i₀ j₀ : ∀ sec, Fin (n sec)) (hne : ∀ sec, i₀ sec ≠ j₀ sec)
    (evalPt : ∀ sec, Fin (n sec) → F) (heval0 : ∀ sec, evalPt sec (i₀ sec) = 0)
    (heval1 : ∀ sec, evalPt sec (j₀ sec) ≠ 0) (sec₀ : ℕ) (hk : 1 ≤ k sec₀) (r₀ : Res)
    {ε : ℕ → Res → ℝ≥0} (hε : ε sec₀ r₀ < ((2 * k sec₀).choose (k sec₀) : ℝ≥0)⁻¹)
    (Within : ℕ → Res →
      (∀ sec, CorruptDealerStrategy F (n sec) (k sec) {i₀ sec, j₀ sec}) → Prop)
    (hw : Within sec₀ r₀ fun sec => halfCheckCorruptStrategy F (i₀ sec) (j₀ sec) (hne sec)) :
    ¬ Game.SuccWithin (fun adv sec =>
        corruptDealerCheatGame (evalPt sec) 1 {i₀ sec, j₀ sec} (adv sec)) Within ε := by
  classical
  have heq : Game.succProbability (corruptDealerCheatGame (evalPt sec₀) 1 {i₀ sec₀, j₀ sec₀}
      (halfCheckCorruptStrategy F (k := k sec₀) (i₀ sec₀) (j₀ sec₀) (hne sec₀))) =
      ((2 * k sec₀).choose (k sec₀) : ℝ≥0)⁻¹ := by
    rw [corruptDealerCheatGame]
    convert succProbability_eq_inv_choose_of_iff hk (i₀ sec₀) (j₀ sec₀) _
      (halfCheckCorrupt_cheat_iff hk (hne sec₀) (heval0 sec₀) (heval1 sec₀))
  exact Game.SuccWithin.not_of_lt sec₀ r₀ _ hw (heq ▸ hε)

/-- Vanishing polynomial `∏ i ∈ H, (X - C (evalPt i))` of degree at most `|H|`. -/
@[expose] noncomputable def equivocatePoly {F : Type} [Field F] {n : ℕ} (evalPt : Fin n → F)
    (H : Finset (Fin n)) : Polynomial F :=
  ∏ i ∈ H, (Polynomial.X - Polynomial.C (evalPt i))

private theorem equivocatePoly_natDegree_le {F : Type} [Field F] {n : ℕ} (evalPt : Fin n → F)
    (H : Finset (Fin n)) : (equivocatePoly evalPt H).natDegree ≤ H.card := by
  classical
  refine (Polynomial.natDegree_prod_le H fun i => Polynomial.X - Polynomial.C (evalPt i)).trans ?_
  simp

private theorem equivocatePoly_eval_mem {F : Type} [Field F] {n : ℕ} (evalPt : Fin n → F)
    {H : Finset (Fin n)} {i : Fin n} (hi : i ∈ H) :
    (equivocatePoly evalPt H).eval (evalPt i) = 0 := by
  rw [equivocatePoly, Polynomial.eval_prod]
  exact Finset.prod_eq_zero hi (by simp)

private theorem equivocatePoly_eval_zero_ne {F : Type} [Field F] {n : ℕ} (evalPt : Fin n → F)
    {H : Finset (Fin n)} (hzero : ∀ i ∈ H, evalPt i ≠ 0) :
    (equivocatePoly evalPt H).eval 0 ≠ 0 := by
  rw [equivocatePoly, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro i hi
  simp [hzero i hi]

private theorem succProbability_eq_one_of_forall {α : Type*}
    (μ : PMF α) (P : α → Prop) [DecidablePred P] (h : ∀ a, P a) :
    Game.succProbability (μ.map fun a => decide (P a)) = 1 := by
  rw [← ENNReal.coe_inj, Game.coe_succProbability_ennreal, ENNReal.coe_one,
    pmf_apply_true_eq, PMF.toOuterMeasure_map_apply]
  have huniv : (fun a => decide (P a)) ⁻¹' {true} = Set.univ := by ext a; simp [h a]
  rw [huniv, PMF.toOuterMeasure_apply, Set.indicator_univ]
  exact PMF.tsum_coe _

/-- **`|H| ≤ t` threshold-violation equivocation break:** when `H.card ≤ t` and `evalPt` is
nonzero on `H`, an all-zero dealer passes `PrivateVerificationConsistent` with probability `1`,
yet two distinct degree-`≤ t` polynomials (`0` and `equivocatePoly`, where
`equivocatePoly.eval 0 ≠ 0`) both interpolate the committed pieces on `H` and both avoid
`Disqualified` for every `D`. -/
theorem threshold_equivocation_break {F : Type} [Field F] [DecidableEq F] {n t k : ℕ}
    (hk : 1 ≤ k) (evalPt : Fin n → F) (H : Finset (Fin n)) (hle : H.card ≤ t)
    (hzero : ∀ i ∈ H, evalPt i ≠ 0) :
    let d0 : DealerStrategy F n k :=
      { piece := fun _ => 0, masks := fun _ _ _ => 0,
        checks := fun i _ _ => ⟨1, if i ∈ H then 0 else (equivocatePoly evalPt H).eval (evalPt i)⟩,
        reply := fun _ _ _ => .approve }
    let out0 : Phase2Outcome F n := ⟨fun _ => false, fun _ => none⟩
    (equivocatePoly evalPt H).eval 0 ≠ 0 ∧
      Game.succProbability (open Classical in (PMF.uniformOfFintype (Challenges n k)).map fun D =>
        decide (PrivateVerificationConsistent d0 D H ∧
          (∃ p : Polynomial F, p.natDegree ≤ t ∧ p.eval 0 = 0 ∧
            ∀ i ∈ H, p.eval (evalPt i) = committedPieceVal d0 out0 i) ∧
          (∃ p : Polynomial F, p.natDegree ≤ t ∧
            p.eval 0 = (equivocatePoly evalPt H).eval 0 ∧
            ∀ i ∈ H, p.eval (evalPt i) = committedPieceVal d0 out0 i) ∧
          (∃ rev₀ rev₁ : RevealInput F n k,
            HonestPhase3 d0 D H out0 rev₀ ∧ HonestPhase3 d0 D H out0 rev₁ ∧
            ¬ Disqualified evalPt t d0 D H out0 rev₀ ∧
            ¬ Disqualified evalPt t d0 D H out0 rev₁ ∧
            rev₀.poly.eval 0 ≠ rev₁.poly.eval 0))) = 1 := by
  classical
  dsimp only
  have hne0 := equivocatePoly_eval_zero_ne evalPt hzero
  let d0 : DealerStrategy F n k :=
    { piece := fun _ => 0, masks := fun _ _ _ => 0,
      checks := fun i _ _ => ⟨1, if i ∈ H then 0 else (equivocatePoly evalPt H).eval (evalPt i)⟩,
      reply := fun _ _ _ => .approve }
  let out0 : Phase2Outcome F n := ⟨fun _ => false, fun _ => none⟩
  refine ⟨hne0, ?_⟩
  convert succProbability_eq_one_of_forall (PMF.uniformOfFintype (Challenges n k)) _ fun D => ?_
  refine ⟨?_, ⟨0, by simp, by simp, fun i _ => ?_⟩,
    ⟨equivocatePoly evalPt H, (equivocatePoly_natDegree_le evalPt H).trans hle, rfl,
      fun i hi => ?_⟩, ?_⟩
  · intro i hi j hj _ _
    have hc : ((D (i, j)).valᶜ : Finset (Fin (2 * k))).Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin, (D (i, j)).property]; omega
    exact let ⟨r, hr⟩ := hc; ⟨r, Finset.mem_compl.mp hr, by simp [hi, CheckVec.Verify]⟩
  · simp [committedPieceVal, committedPiece]
  · simp [committedPieceVal, committedPiece, equivocatePoly_eval_mem evalPt hi]
  · let rev0 : RevealInput F n k :=
      { poly := 0, msg := fun i j => honestRevealMsg d0 D i j, corruptVote := fun _ => false }
    let rev1 : RevealInput F n k :=
      { poly := equivocatePoly evalPt H
        msg := fun i j => if i ∈ H then honestRevealMsg d0 D i j
          else ⟨(equivocatePoly evalPt H).eval (evalPt i), fun _ => 0, none⟩
        corruptVote := fun _ => false }
    refine ⟨rev0, rev1, fun _ _ _ _ _ _ => rfl, fun i hi _ _ _ _ => by simp [rev1, hi, d0], ?_,
      ?_, by simpa [rev0, rev1] using hne0.symm⟩
    · intro hdisq
      have hsub : (Finset.univ.filter fun j => revealVote evalPt t d0 D H out0 rev0 j = true) =
          ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, revealVote, rev0, honestVote, out0, d0]
        split_ifs <;> simp [honestRevealMsg]
      dsimp only [d0, out0] at hsub
      rw [Disqualified, hsub] at hdisq
      simp at hdisq
    · intro hdisq
      have hsub : (Finset.univ.filter fun j => revealVote evalPt t d0 D H out0 rev1 j = true) =
          ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, revealVote, rev1, honestVote, out0, d0]
        split_ifs with hj
        · simp only [decide_eq_true_eq, not_or]
          refine ⟨Nat.not_lt.mpr ((equivocatePoly_natDegree_le evalPt H).trans hle),
            fun h => h (equivocatePoly_eval_mem evalPt hj), fun ⟨_, hfalse, _⟩ => hfalse,
            fun ⟨i, hi_rest⟩ => ?_⟩
          by_cases hi : i ∈ H
          · simp [hi, honestRevealMsg, equivocatePoly_eval_mem evalPt hi] at hi_rest
          · simp [hi] at hi_rest
        · simp
      dsimp only [d0, out0] at hsub
      rw [Disqualified, hsub] at hdisq
      simp at hdisq

/-- **`|Hᶜ| ≥ t + 1` corrupt-framing completeness break:** when corrupt parties number at least
`t + 1`, they can disqualify a completely honest zero-forgery dealer with probability `1`
(refuting any completeness `SuccWithin` bound strictly below `1`). -/
theorem honestDealer_corruptFraming_break {F : Type} [Field F] [DecidableEq F] {Res : Type*}
    (n t k : ℕ → ℕ) (evalPt : ∀ sec, Fin (n sec) → F) (H : ∀ sec, Finset (Fin (n sec)))
    (hc : ∀ sec, t sec + 1 ≤ (H sec)ᶜ.card)
    (sec₀ : ℕ) (r₀ : Res) {ε : ℕ → Res → ℝ≥0} (hε : ε sec₀ r₀ < 1)
    (Within : ℕ → Res →
      (∀ sec, Challenges (n sec) (k sec) → HonestExecution F (n sec) (k sec)) → Prop)
    (hw : Within sec₀ r₀ fun sec D =>
      let d : DealerStrategy F (n sec) (k sec) :=
        { piece := fun _ => 0, masks := fun _ _ _ => 0, checks := fun _ _ _ => ⟨1, 0⟩,
          reply := fun _ _ _ => .approve }
      ⟨d, ⟨fun _ => false, fun _ => none⟩,
        ⟨0, fun i j => honestRevealMsg d D i j, fun _ => true⟩⟩) :
    ¬ Game.SuccWithin (fun exec sec =>
        (PMF.uniformOfFintype (Challenges (n sec) (k sec))).map fun D =>
          decide (Disqualified (evalPt sec) (t sec) (exec sec D).dealer D (H sec)
            (exec sec D).outcome (exec sec D).reveal)) Within ε := by
  let d0 : DealerStrategy F (n sec₀) (k sec₀) :=
    { piece := fun _ => 0, masks := fun _ _ _ => 0, checks := fun _ _ _ => ⟨1, 0⟩,
      reply := fun _ _ _ => .approve }
  have heq : Game.succProbability ((PMF.uniformOfFintype (Challenges (n sec₀) (k sec₀))).map
      fun D => decide (Disqualified (evalPt sec₀) (t sec₀) d0 D (H sec₀)
        ⟨fun _ => false, fun _ => none⟩
        ⟨0, fun i j => honestRevealMsg d0 D i j, fun _ => true⟩)) = 1 :=
    succProbability_eq_one_of_forall _ _ fun D => (hc sec₀).trans (Finset.card_le_card fun j hj =>
      by simp [Finset.mem_filter, revealVote, Finset.mem_compl.mp hj])
  exact Game.SuccWithin.not_of_lt sec₀ r₀ _ hw (heq ▸ hε)

/-- **Constant-challenge break:** if challenges are deterministic (`PMF.pure D₀`) rather than
uniformly random, a corrupt dealer tailored to `D₀` fails `PrivateVerificationConsistent` with
probability `1`, refuting any `SuccWithin` bound `< 1`. -/
theorem constantChallenge_break {F : Type} [Field F] {Res : Type*}
    (n k : ℕ → ℕ) (D₀ : ∀ sec, Challenges (n sec) (k sec))
    (i₀ j₀ : ∀ sec, Fin (n sec)) (H : ∀ sec, Finset (Fin (n sec)))
    (hi₀ : ∀ sec, i₀ sec ∈ H sec) (hj₀ : ∀ sec, j₀ sec ∈ H sec)
    (hne : ∀ sec, i₀ sec ≠ j₀ sec) (sec₀ : ℕ) (r₀ : Res)
    {ε : ℕ → Res → ℝ≥0} (hε : ε sec₀ r₀ < 1)
    (Within : ℕ → Res → (∀ sec, DealerStrategy F (n sec) (k sec)) → Prop)
    (hw : Within sec₀ r₀ fun sec =>
      { piece := fun _ => 0
        masks := fun _ _ _ => 0
        checks := fun i j r =>
          if i = i₀ sec ∧ j = j₀ sec then ⟨1, if r ∈ (D₀ sec (i₀ sec, j₀ sec)).val then 0 else 1⟩
          else ⟨1, 0⟩
        reply := fun _ _ _ => .approve }) :
    ¬ Game.SuccWithin (fun d sec =>
        open Classical in
        (PMF.pure (D₀ sec)).map fun D =>
          decide (¬ PrivateVerificationConsistent (d sec) D (H sec))) Within ε := by
  classical
  let d0 : DealerStrategy F (n sec₀) (k sec₀) :=
    { piece := fun _ => 0
      masks := fun _ _ _ => 0
      checks := fun i j r =>
        if i = i₀ sec₀ ∧ j = j₀ sec₀ then
          ⟨1, if r ∈ (D₀ sec₀ (i₀ sec₀, j₀ sec₀)).val then 0 else 1⟩
        else ⟨1, 0⟩
      reply := fun _ _ _ => .approve }
  have heq : Game.succProbability ((PMF.pure (D₀ sec₀)).map fun D =>
      decide (¬ PrivateVerificationConsistent d0 D (H sec₀))) = 1 := by
    rw [← ENNReal.coe_inj, Game.coe_succProbability_ennreal, ENNReal.coe_one, PMF.map_apply]
    have hfail : ¬ PrivateVerificationConsistent d0 (D₀ sec₀) (H sec₀) := by
      intro hcons
      have hrecv := hcons (i₀ sec₀) (hi₀ sec₀) (j₀ sec₀) (hj₀ sec₀) (hne sec₀) (by
        intro r hr
        simp [d0, CheckVec.Verify, hr])
      dsimp [d0, DealerReply.RecvAccepts, CutChoose.RecvAccepts] at hrecv
      obtain ⟨r', hr', hv⟩ := hrecv
      simp [CheckVec.Verify, hr'] at hv
    rw [tsum_eq_single (D₀ sec₀)]
    · simp [PMF.pure_apply, hfail]
    · intro a ha
      simp [PMF.pure_apply, ha]
  exact Game.SuccWithin.not_of_lt sec₀ r₀ _ hw (heq ▸ hε)

end Cslib.Crypto.Protocols.MPC.WeakSecretSharing
