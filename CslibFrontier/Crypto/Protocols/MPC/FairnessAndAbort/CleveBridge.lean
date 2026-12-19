/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.CleveLowerBound
public import CslibFrontier.Crypto.Protocols.MPC.CleveMultiparty
public import CslibFrontier.Crypto.Protocols.MPC.FairnessAndAbort.Hierarchy

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cleve Fairness-Impossibility Bridge for Malicious MPC

This module bridges the finite-round two-party and multiparty fail-stop coin-flipping bias lower
bounds of `Cslib.Crypto.Protocols.MPC.CleveLowerBound` and `CleveMultiparty` ([Cleve1986],
Sections 2.1–2.2, pp. 364–367 and Sections 3.1–3.2, pp. 367–368) into the canonical output-delivery
hierarchy of `FairnessAndAbort.Hierarchy`:

* Lifts `cleve_exists_half_biasing_abort` directly into `Game.guessingAdvantage : ℝ≥0`.
* Proves finite-round bias lower bounds and impossibility theorems for both
  `GuaranteedOutputDelivery` (`ε < (1 / 2 - δ) / (2 * r + 1)`) and `FairSecurity`
  (`(3 / 2) * ε < (1 / 2 - δ) / (2 * r + 1)`) on `twoPartyFailStopRealModel P`.
* Proves the multiparty dishonest-majority (`k ≥ ⌈m / 2⌉` and `n = 2t`) impossibility corollaries
  on `multipartyFailStopRealModel proto q`.
* Contrasts these impossibility theorems with an explicit dishonest-majority coin-flipping model
  `coinFlipWithIdAbortModel m` achieving exact (`0`-error) `IdentifiableAbort k 0` and
  `SecureWithAbort .unanimous k 0` for every `k ≤ m`.

## References

* [R. Cleve, *Limits on the Security of Coin Flips when Half the Processors Are Faulty*][Cleve1986],
  Sections 2.1–2.2 (pp. 364–367) and Sections 3.1–3.2 (pp. 367–368).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.FairnessAndAbort

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Malicious
open Cslib.Crypto.Protocols.MPC.CleveLowerBound Cslib.Probability
open scoped NNReal

/-- Ideal `m`-party fair coin-flipping functionality: samples a uniform bit `b` and outputs `b` to
all `m` parties. -/
@[expose] noncomputable def coinFlipFunctionality (m : ℕ) :
    OptFunctionality (Fin m) (fun _ => Unit) (fun _ => Bool) :=
  fun _ => (PMF.uniformOfFintype Bool).map fun b _ => b

/-- Projecting `idealGOD` of `coinFlipFunctionality m` onto any honest party's output yields
`some b` for a uniform bit `b`. -/
@[simp]
theorem map_honestOut_idealGOD_coinFlip {m : ℕ} {C : Finset (Fin m)} {AdvOut : Type}
    (S : DeliverySimulator (Fin m) (fun _ => Unit) (fun _ => Bool) C AdvOut)
    (h : Fin m) (hh : h ∉ C) :
    (idealGOD (coinFlipFunctionality m) C S (fun _ => ())).map
      (fun o => o.outcome.honestOut h hh) = (PMF.uniformOfFintype Bool).map some := by
  simp only [idealGOD, idealDelivery, coinFlipFunctionality, pmf_norm]
  have hfin : ∀ st (b : Bool),
      PMF.map (fun _ => some b) (S.finish st fun _ => b) = PMF.pure (some b) := fun st b =>
    PMF.map_const _ (some b)
  simp only [hfin, PMF.bind_const]
  rfl

/-- The probability that an honest party `h ∉ C` receives `some true` in `idealGOD` of
`coinFlipFunctionality m` is `1 / 2`. -/
theorem prob_idealGOD_coinFlip_true {m : ℕ} {C : Finset (Fin m)} {AdvOut : Type}
    (S : DeliverySimulator (Fin m) (fun _ => Unit) (fun _ => Bool) C AdvOut)
    (h : Fin m) (hh : h ∉ C) :
    Pr[idealGOD (coinFlipFunctionality m) C S (fun _ => ()),
      {o | o.outcome.honestOut h hh = some true}] = 1 / 2 := by
  have hmem :
      ((idealGOD (coinFlipFunctionality m) C S (fun _ => ())).toOuterMeasure
        {o | o.outcome.honestOut h hh = some true}) =
      ((idealGOD (coinFlipFunctionality m) C S (fun _ => ())).map
        (fun o => o.outcome.honestOut h hh)) (some true) :=
    (Cslib.Probability.PMF.map_apply_eq_toOuterMeasure _ _ _).symm
  change ((idealGOD (coinFlipFunctionality m) C S (fun _ => ())).toOuterMeasure
    {o | o.outcome.honestOut h hh = some true}).toReal = 1 / 2
  rw [hmem, map_honestOut_idealGOD_coinFlip, PMF.map_apply, tsum_bool]
  simp

private theorem map_honestOut_idealFairBlamed_coinFlip {m : ℕ} {C : Finset (Fin m)}
    {AdvOut : Type} (S : DetectableFairSimulator (Fin m) (fun _ => Unit) (fun _ => Bool) C AdvOut)
    (h : Fin m) (hh : h ∉ C) :
    (idealFairBlamed (coinFlipFunctionality m) C S (fun _ => ())).map
        (fun o => o.outcome.honestOut h hh) =
      (S.chooseAction (fun _ => ())).bind fun act =>
        match act with
        | .inl _ => PMF.pure none
        | .inr _ => (PMF.uniformOfFintype Bool).map some := by
  simp only [idealFairBlamed, idealFairDetectable, coinFlipFunctionality, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun act => ?_)
  cases act with
  | inl p =>
    simp only [IdentifiableAbortOutcome.ofDetectable, pmf_norm]
    exact PMF.map_const _ none
  | inr p =>
    simp only [IdentifiableAbortOutcome.ofDetectable, pmf_norm]
    have hfin : ∀ b : Bool,
        PMF.map (fun _ => some b) (S.finishDeliver p.2 fun _ => b) = PMF.pure (some b) := fun b =>
      PMF.map_const _ (some b)
    simp only [hfin]
    rfl

private theorem prob_idealFairBlamed_coinFlip_true {m : ℕ} {C : Finset (Fin m)} {AdvOut : Type}
    (S : DetectableFairSimulator (Fin m) (fun _ => Unit) (fun _ => Bool) C AdvOut)
    (h : Fin m) (hh : h ∉ C) :
    Pr[idealFairBlamed (coinFlipFunctionality m) C S (fun _ => ()),
        {o | o.outcome.honestOut h hh = some true}] =
      (1 - Pr[idealFairBlamed (coinFlipFunctionality m) C S (fun _ => ()),
        {o | o.outcome.honestOut h hh = none}]) / 2 := by
  let μ := idealFairBlamed (coinFlipFunctionality m) C S (fun _ => ())
  let ν := μ.map fun o => o.outcome.honestOut h hh
  have hT : μ.toOuterMeasure {o | o.outcome.honestOut h hh = some true} = ν (some true) :=
    (Cslib.Probability.PMF.map_apply_eq_toOuterMeasure μ _ _).symm
  have hN : μ.toOuterMeasure {o | o.outcome.honestOut h hh = none} = ν none :=
    (Cslib.Probability.PMF.map_apply_eq_toOuterMeasure μ _ _).symm
  have hν : ν = (S.chooseAction (fun _ => ())).bind fun act =>
      match act with | .inl _ => PMF.pure none | .inr _ => (PMF.uniformOfFintype Bool).map some :=
    map_honestOut_idealFairBlamed_coinFlip S h hh
  have hμA_true : ν (some true) =
      (∑' act, (S.chooseAction (fun _ => ())) act * if act.isRight then (1 : ENNReal) else 0) *
        (2 : ENNReal)⁻¹ := by
    rw [hν, PMF.bind_apply, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun act => ?_
    cases act with
    | inl _ => simp
    | inr _ =>
      simp only [Sum.isRight_inr, ↓reduceIte, mul_one, PMF.map_apply]
      rw [tsum_bool]
      simp
  have hμA_none : ν none =
      ∑' act, (S.chooseAction (fun _ => ())) act * if act.isLeft then (1 : ENNReal) else 0 := by
    rw [hν, PMF.bind_apply]
    refine tsum_congr fun act => ?_
    cases act with
    | inl _ => simp
    | inr _ => simp [PMF.map_apply]
  have hsum :
      (∑' act, (S.chooseAction (fun _ => ())) act * if act.isLeft then (1 : ENNReal) else 0) +
      (∑' act, (S.chooseAction (fun _ => ())) act * if act.isRight then (1 : ENNReal) else 0) =
        1 := by
    rw [← tsum_add]
    calc ∑' act, ((S.chooseAction (fun _ => ())) act * (if act.isLeft then 1 else 0) +
            (S.chooseAction (fun _ => ())) act * (if act.isRight then 1 else 0))
        = ∑' act, (S.chooseAction (fun _ => ())) act := tsum_congr fun act => by
            cases act <;> simp
      _ = 1 := PMF.tsum_coe _
  have hneL : (∑' act, (S.chooseAction (fun _ => ())) act *
      if act.isLeft then (1 : ENNReal) else 0) ≠ ⊤ := by
    rw [← hμA_none]; exact PMF.apply_ne_top ν none
  have hneR : (∑' act, (S.chooseAction (fun _ => ())) act *
      if act.isRight then (1 : ENNReal) else 0) ≠ ⊤ := by
    intro htop
    rw [htop, add_top] at hsum
    exact ENNReal.top_ne_one hsum
  have hadd : (ν none).toReal +
      (∑' act, (S.chooseAction (fun _ => ())) act *
        if act.isRight then (1 : ENNReal) else 0).toReal = 1 := by
    rw [hμA_none, ← ENNReal.toReal_add hneL hneR, hsum, ENNReal.toReal_one]
  change (μ.toOuterMeasure {o | o.outcome.honestOut h hh = some true}).toReal =
    (1 - (μ.toOuterMeasure {o | o.outcome.honestOut h hh = none}).toReal) / 2
  rw [hT, hN, hμA_true, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  linarith

private theorem prob_map_abortOut_eq {r : ℕ} (P : TwoPartyCoinFlip.{0, 0} r)
    (strat : AbortStrategy r) :
    Pr[P.jointCoins.map (P.abortOut strat)] = P.abortProb strat := by
  rw [TwoPartyCoinFlip.abortProb_eq]
  rw [Cslib.Probability.PMF.map_apply_toReal]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases P.abortOut strat c <;> simp

/-- Corrupt party index selected by a two-party fail-stop strategy `strat`. -/
@[expose] def twoPartyCorruptParty {r : ℕ} (P : TwoPartyCoinFlip.{0, 0} r) :
    AbortStrategy r → Fin 2
  | .abortInitial c => c
  | .condAbort t _ => P.sender t

/-- Honest party index targeted by a two-party fail-stop strategy `strat`. -/
@[expose] def twoPartyHonestParty {r : ℕ} (P : TwoPartyCoinFlip.{0, 0} r) :
    AbortStrategy r → Fin 2
  | .abortInitial 0 => 1
  | .abortInitial 1 => 0
  | .condAbort t _ => if P.sender t = 0 then 1 else 0

/-- The targeted honest party never equals the corrupt party of `strat`. -/
theorem twoPartyHonestParty_notMem_singleton {r : ℕ} (P : TwoPartyCoinFlip.{0, 0} r)
    (strat : AbortStrategy r) :
    twoPartyHonestParty P strat ∉ ({twoPartyCorruptParty P strat} : Finset (Fin 2)) := by
  rw [Finset.mem_singleton]
  cases strat with
  | abortInitial c =>
    fin_cases c <;> simp [twoPartyHonestParty, twoPartyCorruptParty]
  | condAbort t _ =>
    dsimp only [twoPartyHonestParty, twoPartyCorruptParty]
    have hs := (P.sender t).isLt
    split_ifs with h0
    · rw [h0]; decide
    · intro heq; omega

/-- Blamed real-world fail-stop model induced by a `TwoPartyCoinFlip r`: when `C = ∅`, executes
honestly; when `C.Nonempty`, admits every `strat : AbortStrategy r` whose corrupt party belongs to
`C` and delivers the honest party's fallback output bit `P.abortOut strat c` (never outputting
`none`). -/
@[expose] noncomputable def twoPartyFailStopRealModel {r : ℕ} (P : TwoPartyCoinFlip.{0, 0} r) :
    BlamedRealModel.{0} (Fin 2) (fun _ => Unit) (fun _ => Bool) where
  Adv C := Option {strat : AbortStrategy r // twoPartyCorruptParty P strat ∈ C}
  AdvOut _ := PUnit
  exec {_C} A _ :=
    match A with
    | none =>
      P.jointCoins.map fun c =>
        ⟨⟨fun i _ => some (if i = 0 then P.out₀ (Fin.last r) c else P.out₁ (Fin.last r) c), ()⟩,
          none⟩
    | some ⟨strat, _⟩ =>
      P.jointCoins.map fun c => ⟨⟨fun _ _ => some (P.abortOut strat c), ()⟩, none⟩

/-- Cleve's two-party bias lower bound lifted to `Game.guessingAdvantage : ℝ≥0`. -/
theorem cleve_twoParty_guessingAdvantage_ge {r : ℕ} (P : TwoPartyCoinFlip.{0, 0} r) :
    ∃ strat : AbortStrategy r,
      (1 / 2 - P.disagreeProb) / (2 * r + 1 : ℝ) ≤
        (Game.guessingAdvantage (P.jointCoins.map (P.abortOut strat)) : ℝ) := by
  obtain ⟨strat, hstrat⟩ := cleve_exists_half_biasing_abort P
  refine ⟨strat, ?_⟩
  rw [Game.coe_guessingAdvantage, Game.coe_succProbability]
  have hp := prob_map_abortOut_eq P strat
  change ((P.jointCoins.map (P.abortOut strat)) true).toReal = P.abortProb strat at hp
  rwa [hp]

private theorem prob_twoPartyFailStop_true {r : ℕ} (P : TwoPartyCoinFlip.{0, 0} r)
    (strat : AbortStrategy r) {C : Finset (Fin 2)} (hadm : twoPartyCorruptParty P strat ∈ C)
    (h : Fin 2) (hh : h ∉ C) :
    Pr[(twoPartyFailStopRealModel P).exec (C := C) (some ⟨strat, hadm⟩) (fun _ => ()),
      {o | o.outcome.honestOut h hh = some true}] = P.abortProb strat := by
  rw [← prob_map_abortOut_eq P strat]
  let A : (twoPartyFailStopRealModel P).Adv C := some ⟨strat, hadm⟩
  let μ := (twoPartyFailStopRealModel P).exec A (fun _ => ())
  have hmem : μ.toOuterMeasure {o | o.outcome.honestOut h hh = some true} =
      (μ.map fun o => decide (o.outcome.honestOut h hh = some true)) true :=
    (Cslib.Probability.PMF.map_decide_apply_true μ _).symm
  have hmap : μ.map (fun o => decide (o.outcome.honestOut h hh = some true)) =
      P.jointCoins.map (P.abortOut strat) := by
    simp only [μ, A, twoPartyFailStopRealModel, PMF.map_comp, Function.comp_def]
    refine congrArg (fun f => P.jointCoins.map f) (funext fun c => ?_)
    cases P.abortOut strat c <;> rfl
  change (μ.toOuterMeasure {o | o.outcome.honestOut h hh = some true}).toReal = _
  rw [hmem, hmap]

/-- Any two-party fail-stop coin-flipping protocol achieving `GuaranteedOutputDelivery 1 ε`
must have error `ε ≥ (1 / 2 - P.disagreeProb) / (2 * r + 1)`. -/
theorem cleve_twoParty_god_bias_lower_bound {r : ℕ} (P : TwoPartyCoinFlip.{0, 0} r) {ε : ℝ≥0}
    (hgod : GuaranteedOutputDelivery 1 ε (twoPartyFailStopRealModel P) (coinFlipFunctionality 2)) :
    (1 / 2 - P.disagreeProb) / (2 * r + 1 : ℝ) ≤ (ε : ℝ) := by
  obtain ⟨strat, hstrat⟩ := cleve_exists_half_biasing_abort P
  let c := twoPartyCorruptParty P strat
  let h := twoPartyHonestParty P strat
  have hh : h ∉ ({c} : Finset (Fin 2)) := twoPartyHonestParty_notMem_singleton P strat
  have hadm : twoPartyCorruptParty P strat ∈ ({c} : Finset (Fin 2)) := Finset.mem_singleton_self c
  obtain ⟨S, hS⟩ := hgod {c} (by simp) (some ⟨strat, hadm⟩)
  have hE := hS (fun _ => ()) {o | o.outcome.honestOut h hh = some true}
  rw [prob_idealGOD_coinFlip_true S h hh, prob_twoPartyFailStop_true P strat hadm h hh] at hE
  exact hstrat.trans hE

/-- **Cleve GOD impossibility (two-party)**: no `r`-message two-party coin-flipping protocol with
disagreement `P.disagreeProb` achieves `GuaranteedOutputDelivery 1 ε` for
`ε < (1 / 2 - P.disagreeProb) / (2 * r + 1)`. -/
theorem not_god_twoPartyCoinFlip {r : ℕ} (P : TwoPartyCoinFlip.{0, 0} r) {ε : ℝ≥0}
    (hε : (ε : ℝ) < (1 / 2 - P.disagreeProb) / (2 * r + 1 : ℝ)) :
    ¬ GuaranteedOutputDelivery 1 ε (twoPartyFailStopRealModel P) (coinFlipFunctionality 2) :=
  fun hgod => not_le_of_gt hε (cleve_twoParty_god_bias_lower_bound P hgod)

/-- Any non-aborting two-party fail-stop coin-flipping protocol achieving `FairSecurity 1 ε`
must have `(1 / 2 - P.disagreeProb) / (2 * r + 1) ≤ (3 / 2) * ε`. -/
theorem cleve_twoParty_fair_bias_lower_bound {r : ℕ} (P : TwoPartyCoinFlip.{0, 0} r) {ε : ℝ≥0}
    (hfair : FairSecurity 1 ε (twoPartyFailStopRealModel P) (coinFlipFunctionality 2)) :
    (1 / 2 - P.disagreeProb) / (2 * r + 1 : ℝ) ≤ (3 / 2 : ℝ) * (ε : ℝ) := by
  obtain ⟨strat, hstrat⟩ := cleve_exists_half_biasing_abort P
  let c := twoPartyCorruptParty P strat
  let h := twoPartyHonestParty P strat
  have hh : h ∉ ({c} : Finset (Fin 2)) := twoPartyHonestParty_notMem_singleton P strat
  have hadm : twoPartyCorruptParty P strat ∈ ({c} : Finset (Fin 2)) := Finset.mem_singleton_self c
  let A : (twoPartyFailStopRealModel P).Adv {c} := some ⟨strat, hadm⟩
  obtain ⟨S, hS⟩ := hfair {c} (by simp) A
  let μR := (twoPartyFailStopRealModel P).exec A (fun _ => ())
  let μI := idealFairBlamed (coinFlipFunctionality 2) {c} S (fun _ => ())
  have hrealNone : Pr[μR, {o | o.outcome.honestOut h hh = none}] = 0 := by
    have hz : μR.toOuterMeasure {o | o.outcome.honestOut h hh = none} = 0 :=
      Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun o ho hmem => by
        supp_cases ho [μR, A, twoPartyFailStopRealModel]
        change some _ = none at hmem
        cases hmem
    simp [hz]
  have hE1 := hS (fun _ => ()) {o | o.outcome.honestOut h hh = some true}
  have hE2 := hS (fun _ => ()) {o | o.outcome.honestOut h hh = none}
  rw [prob_twoPartyFailStop_true P strat hadm h hh] at hE1
  rw [hrealNone, zero_sub, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg] at hE2
  have hidealTrue := prob_idealFairBlamed_coinFlip_true S h hh
  have hmid : |Pr[μI, {o | o.outcome.honestOut h hh = some true}] - 1 / 2| =
      Pr[μI, {o | o.outcome.honestOut h hh = none}] / 2 := by
    rw [hidealTrue]
    have hnn : 0 ≤ Pr[μI, {o | o.outcome.honestOut h hh = none}] := ENNReal.toReal_nonneg
    rw [show (1 - Pr[μI, {o | o.outcome.honestOut h hh = none}]) / 2 - 1 / 2 =
      -(Pr[μI, {o | o.outcome.honestOut h hh = none}] / 2) by ring, abs_neg,
      abs_of_nonneg (by linarith)]
  have htri := abs_sub_le (P.abortProb strat)
    Pr[μI, {o | o.outcome.honestOut h hh = some true}] (1 / 2)
  linarith

/-- **Cleve fairness impossibility (two-party)**: no `r`-message fail-stop two-party coin-flipping
protocol achieves `FairSecurity 1 ε` when `(3 / 2) * ε < (1 / 2 - P.disagreeProb) / (2 * r + 1)`. -/
theorem not_fair_twoPartyCoinFlip {r : ℕ} (P : TwoPartyCoinFlip.{0, 0} r) {ε : ℝ≥0}
    (hε : (3 / 2 : ℝ) * (ε : ℝ) < (1 / 2 - P.disagreeProb) / (2 * r + 1 : ℝ)) :
    ¬ FairSecurity 1 ε (twoPartyFailStopRealModel P) (coinFlipFunctionality 2) :=
  fun hfair => not_le_of_gt hε (cleve_twoParty_fair_bias_lower_bound P hfair)

/-! #### Multiparty dishonest-majority Cleve corollary and ID-Abort contrast -/

/-- Blamed real-world fail-stop model induced by an `m`-party plain point-to-point protocol
`proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool)` with quit messages `q`
under the balanced partition `halfSide m` (`m ≥ 2`). -/
@[expose] noncomputable def multipartyFailStopRealModel {m : ℕ} (hm : 2 ≤ m)
    {sc : Schedule m noOracleSpec} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) :
    BlamedRealModel.{0} (Fin m) (fun _ => Unit) (fun _ => Bool) where
  Adv C := Option {strat : AbortStrategy sc.length // strat.corruptCoalition (halfSide m) = C}
  AdvOut _ := PUnit
  exec {_C} A _ :=
    let rep₀ : Fin m := ⟨0, by omega⟩
    let rep₁ : Fin m := ⟨(m + 1) / 2, by omega⟩
    let hrep₀ : halfSide m rep₀ = 0 := by
      simp only [halfSide, rep₀, ite_eq_left_iff, not_lt]; omega
    let hrep₁ : halfSide m rep₁ = 1 := by simp [halfSide, rep₁]
    match A with
    | none =>
      (ProbComp.eval (OracleComp.pi proto.sampleCoins)).map fun coins =>
        ⟨⟨fun i _ => some (protocolOutDet proto (fun _ => ()) coins i), ()⟩, none⟩
    | some ⟨strat, _⟩ =>
      (ProbComp.eval (OracleComp.pi proto.sampleCoins)).map fun coins =>
        ⟨⟨fun _ _ =>
          some (protocolOutFailStop proto q (halfSide m) rep₀ hrep₀ rep₁ hrep₁ strat coins),
          ()⟩, none⟩

/-- Honest agreement probability between the two canonical balanced-partition representatives
`⟨0, _⟩` and `⟨(m + 1) / 2, _⟩` in `proto`. -/
@[expose] noncomputable def multipartyAgreeProb {m : ℕ} (hm : 2 ≤ m)
    {sc : Schedule m noOracleSpec} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool)) : ℝ :=
  Pr[(proto.evalWith noOracleWorld (fun _ => ())).map
    fun res => decide (res.2 ⟨0, by omega⟩ = res.2 ⟨(m + 1) / 2, by omega⟩)]

private theorem prob_multipartyFailStop_true {m : ℕ} (hm : 2 ≤ m)
    {sc : Schedule m noOracleSpec} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) (strat : AbortStrategy sc.length)
    (h : Fin m) (hh : h ∉ strat.corruptCoalition (halfSide m)) :
    let rep₀ : Fin m := ⟨0, by omega⟩
    let rep₁ : Fin m := ⟨(m + 1) / 2, by omega⟩
    let hrep₀ : halfSide m rep₀ = 0 := by
      simp only [halfSide, rep₀, ite_eq_left_iff, not_lt]; omega
    let hrep₁ : halfSide m rep₁ = 1 := by simp [halfSide, rep₁]
    Pr[(multipartyFailStopRealModel hm proto q).exec (C := strat.corruptCoalition (halfSide m))
        (some ⟨strat, rfl⟩) (fun _ => ()),
        {o | o.outcome.honestOut h hh = some true}] =
      Pr[(ProbComp.eval (OracleComp.pi proto.sampleCoins)).map
        fun coins =>
          protocolOutFailStop proto q (halfSide m) rep₀ hrep₀ rep₁ hrep₁ strat coins] := by
  intro rep₀ rep₁ hrep₀ hrep₁
  let A : (multipartyFailStopRealModel hm proto q).Adv (strat.corruptCoalition (halfSide m)) :=
    some ⟨strat, rfl⟩
  let μR := (multipartyFailStopRealModel hm proto q).exec A (fun _ => ())
  have hmem : μR.toOuterMeasure {o | o.outcome.honestOut h hh = some true} =
      (μR.map fun o => decide (o.outcome.honestOut h hh = some true)) true :=
    (Cslib.Probability.PMF.map_decide_apply_true μR _).symm
  have hmap : μR.map (fun o => decide (o.outcome.honestOut h hh = some true)) =
      (ProbComp.eval (OracleComp.pi proto.sampleCoins)).map
        (fun coins =>
          protocolOutFailStop proto q (halfSide m) rep₀ hrep₀ rep₁ hrep₁ strat coins) := by
    simp only [μR, A, multipartyFailStopRealModel, PMF.map_comp, Function.comp_def]
    refine congrArg (fun f => (ProbComp.eval (OracleComp.pi proto.sampleCoins)).map f)
      (funext fun coins => ?_)
    cases protocolOutFailStop proto q (halfSide m) rep₀ hrep₀ rep₁ hrep₁ strat coins <;> rfl
  change (μR.toOuterMeasure {o | o.outcome.honestOut h hh = some true}).toReal = _
  rw [hmem, hmap]

/-- **Cleve dishonest-majority GOD impossibility (multiparty)**: for `m ≥ 2` parties and any
dishonest-majority corruption threshold `k ≥ ⌈m / 2⌉ = (m + 1) / 2`, no `sc.length`-message
point-to-point protocol achieves `GuaranteedOutputDelivery k ε` when
`ε < (agree - 1 / 2) / (2 * sc.length + 1)`. -/
theorem cleve_multiparty_dishonestMajority_god_impossibility {m : ℕ} (hm : 2 ≤ m)
    {sc : Schedule m noOracleSpec} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) {k : ℕ} (hk : (m + 1) / 2 ≤ k) {ε : ℝ≥0}
    (hε : (ε : ℝ) < (multipartyAgreeProb hm proto - 1 / 2) / (2 * sc.length + 1 : ℝ)) :
    ¬ GuaranteedOutputDelivery k ε (multipartyFailStopRealModel hm proto q)
      (coinFlipFunctionality m) := by
  intro hgod
  obtain ⟨strat, hcard, hrepNotMem, hbias⟩ := mpc_cleve_half_corrupt_bias hm proto q
  let C := strat.corruptCoalition (halfSide m)
  let rep₀ : Fin m := ⟨0, by omega⟩
  let rep₁ : Fin m := ⟨(m + 1) / 2, by omega⟩
  let h := strat.honestRep (halfSide m) rep₀ rep₁
  obtain ⟨S, hS⟩ := hgod C (hcard.trans hk) (some ⟨strat, rfl⟩)
  have hE := hS (fun _ => ()) {o | o.outcome.honestOut h hrepNotMem = some true}
  rw [prob_idealGOD_coinFlip_true S h hrepNotMem,
    prob_multipartyFailStop_true hm proto q strat h hrepNotMem] at hE
  have hle : (multipartyAgreeProb hm proto - 1 / 2) / (2 * sc.length + 1 : ℝ) ≤ (ε : ℝ) :=
    hbias.trans hE
  linarith

/-- **Cleve dishonest-majority fairness impossibility (multiparty)**: for `m ≥ 2` and
`k ≥ (m + 1) / 2`, no fail-stop point-to-point protocol achieves `FairSecurity k ε` when
`(3 / 2) * ε < (agree - 1 / 2) / (2 * sc.length + 1)`. -/
theorem cleve_multiparty_dishonestMajority_fair_impossibility {m : ℕ} (hm : 2 ≤ m)
    {sc : Schedule m noOracleSpec} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) {k : ℕ} (hk : (m + 1) / 2 ≤ k) {ε : ℝ≥0}
    (hε : (3 / 2 : ℝ) * (ε : ℝ) <
      (multipartyAgreeProb hm proto - 1 / 2) / (2 * sc.length + 1 : ℝ)) :
    ¬ FairSecurity k ε (multipartyFailStopRealModel hm proto q)
      (coinFlipFunctionality m) := by
  intro hfair
  obtain ⟨strat, hcard, hrepNotMem, hbias⟩ := mpc_cleve_half_corrupt_bias hm proto q
  let C := strat.corruptCoalition (halfSide m)
  let rep₀ : Fin m := ⟨0, by omega⟩
  let rep₁ : Fin m := ⟨(m + 1) / 2, by omega⟩
  let h := strat.honestRep (halfSide m) rep₀ rep₁
  let A : (multipartyFailStopRealModel hm proto q).Adv C := some ⟨strat, rfl⟩
  obtain ⟨S, hS⟩ := hfair C (hcard.trans hk) A
  let μR := (multipartyFailStopRealModel hm proto q).exec A (fun _ => ())
  let μI := idealFairBlamed (coinFlipFunctionality m) C S (fun _ => ())
  have hrealNone : Pr[μR, {o | o.outcome.honestOut h hrepNotMem = none}] = 0 := by
    have hz : μR.toOuterMeasure {o | o.outcome.honestOut h hrepNotMem = none} = 0 :=
      Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun o ho hmem => by
        supp_cases ho [μR, A, multipartyFailStopRealModel]
        change some _ = none at hmem
        cases hmem
    simp [hz]
  have hE1 := hS (fun _ => ()) {o | o.outcome.honestOut h hrepNotMem = some true}
  have hE2 := hS (fun _ => ()) {o | o.outcome.honestOut h hrepNotMem = none}
  rw [prob_multipartyFailStop_true hm proto q strat h hrepNotMem] at hE1
  rw [hrealNone, zero_sub, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg] at hE2
  have hidealTrue := prob_idealFairBlamed_coinFlip_true S h hrepNotMem
  have hmid : |Pr[μI, {o | o.outcome.honestOut h hrepNotMem = some true}] - 1 / 2| =
      Pr[μI, {o | o.outcome.honestOut h hrepNotMem = none}] / 2 := by
    rw [hidealTrue]
    have hnn : 0 ≤ Pr[μI, {o | o.outcome.honestOut h hrepNotMem = none}] := ENNReal.toReal_nonneg
    rw [show (1 - Pr[μI, {o | o.outcome.honestOut h hrepNotMem = none}]) / 2 - 1 / 2 =
      -(Pr[μI, {o | o.outcome.honestOut h hrepNotMem = none}] / 2) by ring, abs_neg,
      abs_of_nonneg (by linarith)]
  have htri := abs_sub_le
    Pr[(ProbComp.eval (OracleComp.pi proto.sampleCoins)).map
      fun coins => protocolOutFailStop proto q (halfSide m) rep₀
        (by simp only [halfSide, rep₀, ite_eq_left_iff, not_lt]; omega)
        rep₁ (by simp [halfSide, rep₁]) strat coins]
    Pr[μI, {o | o.outcome.honestOut h hrepNotMem = some true}] (1 / 2)
  have hbound : (multipartyAgreeProb hm proto - 1 / 2) / (2 * sc.length + 1 : ℝ) ≤
      (3 / 2 : ℝ) * (ε : ℝ) := by
    change (multipartyAgreeProb hm proto - 1 / 2) / (2 * sc.length + 1 : ℝ) ≤ _ at hbias
    linarith
  linarith

/-- Explicit `n = 2 * t` (`t`-corruption) specialization of Cleve's dishonest-majority GOD
impossibility. -/
theorem cleve_two_t_dishonestMajority_god_impossibility {t : ℕ} (ht : 1 ≤ t)
    {sc : Schedule (2 * t) noOracleSpec} {Coins : Fin (2 * t) → Type}
    (proto : Protocol (2 * t) noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) {ε : ℝ≥0}
    (hε : (ε : ℝ) < (multipartyAgreeProb (by omega) proto - 1 / 2) / (2 * sc.length + 1 : ℝ)) :
    ¬ GuaranteedOutputDelivery t ε (multipartyFailStopRealModel (by omega) proto q)
      (coinFlipFunctionality (2 * t)) :=
  cleve_multiparty_dishonestMajority_god_impossibility (by omega) proto q (by omega) hε

/-- Explicit `m`-party coin-flipping protocol with identifiable abort (contrast with Cleve):
when `C.Nonempty`, corrupted parties learn the coin bit `b` first and may abort while being caught
(`blame = some c` for `c ∈ C`); when `C = ∅`, all parties receive `b` with `blame = none`. -/
@[expose] noncomputable def coinFlipWithIdAbortModel (m : ℕ) :
    BlamedRealModel.{0} (Fin m) (fun _ => Unit) (fun _ => Bool) where
  Adv C := Bool → Option C
  AdvOut _ := Bool
  exec {C} A _ :=
    (PMF.uniformOfFintype Bool).map fun b =>
      if C.Nonempty then
        match A b with
        | none => ⟨⟨fun _ _ => some b, b⟩, none⟩
        | some c => ⟨⟨fun _ _ => none, b⟩, some c.val⟩
      else
        ⟨⟨fun _ _ => some b, false⟩, none⟩

/-- **Dishonest-majority contrast**: unlike `FairSecurity` / `GuaranteedOutputDelivery`,
`coinFlipWithIdAbortModel m` achieves exact (`0`-error) `IdentifiableAbort k 0` and
`SecureWithAbort .unanimous k 0` for every corruption threshold `k ≤ m` (including dishonest
majority `k = m - 1`). -/
theorem coinFlipWithIdAbort_identifiableAbort (m k : ℕ) :
    IdentifiableAbort k 0 (coinFlipWithIdAbortModel m) (coinFlipFunctionality m) ∧
      SecureWithAbort .unanimous k 0 (coinFlipWithIdAbortModel m).toRealModel
        (coinFlipFunctionality m) := by
  have hid : IdentifiableAbort k 0 (coinFlipWithIdAbortModel m) (coinFlipFunctionality m) := by
    intro C _ A
    by_cases hC : C.Nonempty
    · refine ⟨{
        State := PUnit
        chooseInput := fun _ => PMF.pure (fun _ => some (), ())
        decideOutcome := fun _ yC =>
          let b := yC ⟨C.min' hC, C.min'_mem hC⟩
          match A b with
          | none => PMF.pure (.inr b)
          | some c => PMF.pure (.inl (c, b)) }, fun _ => ?_⟩
      simp only [statDistLe_zero_iff, coinFlipWithIdAbortModel, idealIdentifiableAbort,
        coinFlipFunctionality, hC, ↓reduceIte, pmf_norm]
      rw [← PMF.bind_pure_comp]
      refine congrArg (PMF.bind (PMF.uniformOfFintype Bool)) (funext fun b => ?_)
      cases hAb : A b <;> simp [hAb, pmf_norm]
    · refine ⟨{
        State := PUnit
        chooseInput := fun _ => PMF.pure (fun _ => some (), ())
        decideOutcome := fun _ _ => PMF.pure (.inr false) }, fun _ => ?_⟩
      simp only [statDistLe_zero_iff, coinFlipWithIdAbortModel, idealIdentifiableAbort,
        coinFlipFunctionality, hC, ↓reduceIte, pmf_norm]
      rfl
  exact ⟨hid, hid.toUnanimousAbort⟩

end Cslib.Crypto.Protocols.MPC.FairnessAndAbort
