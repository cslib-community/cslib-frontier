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
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cleve Fairness-Impossibility Bridge and `F_Com`-Hybrid Coin Flipping with Identifiable Abort

This module bridges the finite-round two-party and multiparty fail-stop coin-flipping bias lower
bounds of `CleveLowerBound` and `CleveMultiparty` ([Cleve1986], Sections 2.1–2.2, pp. 364–367 and
Sections 3.1–3.2, pp. 367–368) into the canonical `FairnessAndAbort` hierarchy, and contrasts
Cleve's dishonest-majority barrier with a genuine `F_Com`-hybrid commit-and-reveal `m`-party
coin-flipping protocol achieving exact `IdentifiableAbort (m - 1) 0`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.FairnessAndAbort.coinFlipFunctionality`: ideal uniform coin-flip
  functionality delivering a common uniform bit to all `m` parties.
* `Cslib.Crypto.Protocols.MPC.FairnessAndAbort.twoPartyFailStopRealModel`: **non-aborting**
  fail-stop `BlamedRealModel` wrapping `TwoPartyCoinFlip r`.
* `Cslib.Crypto.Protocols.MPC.FairnessAndAbort.multipartyRepFailStopRealModel`: **non-aborting**
  representative-party fail-stop projection `BlamedRealModel` wrapping `MPC.Protocol m
  noOracleSpec` with `QuitMsgs` under the balanced partition `halfSide m`.
* `Cslib.Crypto.Protocols.MPC.FairnessAndAbort.fComCoinFlipDecision`: **purely public** reveal-to-
  outcome/blame decision function reading only `reveals : Fin m → Option Bool` (zero coalition `C`
  and zero adversary `A` parameters).
* `Cslib.Crypto.Protocols.MPC.FairnessAndAbort.FComCoinFlipAdversary`,
  `Cslib.Crypto.Protocols.MPC.FairnessAndAbort.fComCoinFlipRealModel`: genuine two-phase
  `F_Com`-hybrid commit-and-reveal `m`-party coin-flipping protocol with rushing reveal.

## Main results

* `cleve_twoParty_guessingAdvantage_ge`, `cleve_twoParty_god_bias_lower_bound`,
  `not_god_twoPartyCoinFlip`: quantitative `Game.guessingAdvantage` and GOD impossibility for
  two-party `TwoPartyCoinFlip r`.
* `cleve_twoParty_nonAbortingFair_bias_lower_bound`, `not_nonAbortingFair_twoPartyCoinFlip`:
  impossibility of both `PlainFairSecurity` and `DetectableFairSecurity` for non-aborting fail-stop
  two-party coin flipping.
* `cleve_multiparty_dishonestMajority_god_impossibility`,
  `cleve_multiparty_dishonestMajority_nonAbortingFair_impossibility`,
  `cleve_two_t_dishonestMajority_god_impossibility`: multiparty dishonest-majority (`k ≥ ⌈m / 2⌉`
  and `n = 2t`) GOD and non-aborting fairness impossibilities.
* `fComCoinFlip_honest_complete_prob`, `fComCoinFlip_noFalseAccusation_prob`,
  `fComCoinFlip_identifiableAbort`: honest completeness (`Pr = 1`), deterministic zero false
  accusation (`Pr = 0`), and exact dishonest-majority `IdentifiableAbort (m - 1) 0` in the
  `F_Com`-hybrid model.

## References

* [R. Cleve, *Limits on the Security of Coin Flips when Half the Processors Are Faulty*][Cleve1986],
  Sections 2.1–2.2 (pp. 364–367) and Sections 3.1–3.2 (pp. 367–368).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.FairnessAndAbort

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Malicious
open Cslib.Crypto.Protocols.MPC.CleveLowerBound Cslib.Probability
open scoped NNReal

/-! ### 1. Ideal Coin-Flip Functionality and Ideal-World Probability Formulas -/

/-- Ideal `m`-party coin-flipping functionality: ignores all inputs and outputs a single shared
uniform random bit `b : Bool` to all `m` parties. -/
@[expose] noncomputable def coinFlipFunctionality (m : ℕ) :
    OptFunctionality (Fin m) (fun _ => Unit) (fun _ => Bool) :=
  fun _ => (PMF.uniformOfFintype Bool).map fun b _ => b

/-- Projecting any honest party's output from `idealGOD (coinFlipFunctionality m)` yields a uniform
`some b` distribution. -/
@[simp]
theorem map_honestOut_idealGOD_coinFlip {m : ℕ} {C : Finset (Fin m)} {AdvOut : Type}
    (S : DeliverySimulator (Fin m) (fun _ => Unit) (fun _ => Bool) C AdvOut)
    (h : Fin m) (hh : h ∉ C) :
    (idealGOD (coinFlipFunctionality m) C S (fun _ => ())).map (fun o => o.outcome.honestOut h hh) =
      (PMF.uniformOfFintype Bool).map some := by
  simp only [idealGOD, idealDelivery, coinFlipFunctionality, pmf_norm]
  refine (congrArg (PMF.bind (S.chooseInput (fun _ => ()))) (funext fun ⟨_, st⟩ => ?_)).trans
    (PMF.bind_const _ _)
  have hfin : ∀ b : Bool,
      PMF.map (fun _ => some b) (S.finish st fun _ => b) = PMF.pure (some b) := fun b =>
    PMF.map_const _ (some b)
  simp only [hfin]
  rfl

/-- Under `idealGOD (coinFlipFunctionality m)`, every honest party outputs `some true` with
probability exactly `1 / 2`. -/
theorem prob_idealGOD_coinFlip_true {m : ℕ} {C : Finset (Fin m)} {AdvOut : Type}
    (S : DeliverySimulator (Fin m) (fun _ => Unit) (fun _ => Bool) C AdvOut)
    (h : Fin m) (hh : h ∉ C) :
    Pr[idealGOD (coinFlipFunctionality m) C S (fun _ => ()),
        {o | o.outcome.honestOut h hh = some true}] = 1 / 2 := by
  let μ := idealGOD (coinFlipFunctionality m) C S (fun _ => ())
  have hmem : μ.toOuterMeasure {o | o.outcome.honestOut h hh = some true} =
      (μ.map fun o => o.outcome.honestOut h hh) (some true) :=
    (Cslib.Probability.PMF.map_apply_eq_toOuterMeasure μ _ _).symm
  change (μ.toOuterMeasure {o | o.outcome.honestOut h hh = some true}).toReal = 1 / 2
  rw [hmem, map_honestOut_idealGOD_coinFlip S h hh]
  rw [PMF.map_apply, tsum_bool]
  simp [ENNReal.toReal_inv]

private theorem map_honestOut_idealFair_coinFlip {m : ℕ} {C : Finset (Fin m)} {AdvOut : Type}
    (S : FairSimulator (Fin m) (fun _ => Unit) (fun _ => Bool) C AdvOut)
    (h : Fin m) (hh : h ∉ C) :
    (idealFair (coinFlipFunctionality m) C S (fun _ => ())).map (fun o => o.honestOut h hh) =
      (S.chooseAction (fun _ => ())).bind fun act =>
        match act with
        | .inl _ => PMF.pure none
        | .inr _ => (PMF.uniformOfFintype Bool).map some := by
  simp only [idealFair, coinFlipFunctionality, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun act => ?_)
  cases act with
  | inl sa =>
    simp only [pmf_norm]
    exact PMF.map_const _ none
  | inr p =>
    simp only [pmf_norm]
    have hfin : ∀ b : Bool,
        PMF.map (fun _ => some b) (S.finishDeliver p.2 fun _ => b) = PMF.pure (some b) := fun b =>
      PMF.map_const _ (some b)
    simp only [hfin]
    rfl

private theorem prob_idealFair_coinFlip_true {m : ℕ} {C : Finset (Fin m)} {AdvOut : Type}
    (S : FairSimulator (Fin m) (fun _ => Unit) (fun _ => Bool) C AdvOut)
    (h : Fin m) (hh : h ∉ C) :
    Pr[idealFair (coinFlipFunctionality m) C S (fun _ => ()),
        {o | o.honestOut h hh = some true}] =
      (1 - Pr[idealFair (coinFlipFunctionality m) C S (fun _ => ()),
        {o | o.honestOut h hh = none}]) / 2 := by
  let μ := idealFair (coinFlipFunctionality m) C S (fun _ => ())
  let ν := μ.map fun o => o.honestOut h hh
  have hT : μ.toOuterMeasure {o | o.honestOut h hh = some true} = ν (some true) :=
    (Cslib.Probability.PMF.map_apply_eq_toOuterMeasure μ _ _).symm
  have hN : μ.toOuterMeasure {o | o.honestOut h hh = none} = ν none :=
    (Cslib.Probability.PMF.map_apply_eq_toOuterMeasure μ _ _).symm
  have hν : ν = (S.chooseAction (fun _ => ())).bind fun act =>
      match act with | .inl _ => PMF.pure none | .inr _ => (PMF.uniformOfFintype Bool).map some :=
    map_honestOut_idealFair_coinFlip S h hh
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
  change (μ.toOuterMeasure {o | o.honestOut h hh = some true}).toReal =
    (1 - (μ.toOuterMeasure {o | o.honestOut h hh = none}).toReal) / 2
  rw [hT, hN, hμA_true, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  linarith

private theorem prob_map_abortOut_eq {r : ℕ} (P : TwoPartyCoinFlip.{0, 0} r)
    (strat : AbortStrategy r) :
    Pr[P.jointCoins.map (P.abortOut strat)] = P.abortProb strat := by
  rw [TwoPartyCoinFlip.abortProb_eq]
  rw [Cslib.Probability.PMF.map_apply_toReal]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases P.abortOut strat c <;> simp

/-! ### 2. Two-Party Cleve Fail-Stop Impossibility (GOD & Non-Aborting Fairness) -/

/-- Corrupted party index of a two-party fail-stop strategy `strat : AbortStrategy r`. -/
@[expose] def twoPartyCorruptParty {r : ℕ} (P : TwoPartyCoinFlip.{0, 0} r)
    (strat : AbortStrategy r) : Fin 2 :=
  match strat with
  | .abortInitial c => c
  | .condAbort t _ => P.sender t

/-- Honest party index complementary to `twoPartyCorruptParty P strat`. -/
@[expose] def twoPartyHonestParty {r : ℕ} (P : TwoPartyCoinFlip.{0, 0} r)
    (strat : AbortStrategy r) : Fin 2 :=
  if twoPartyCorruptParty P strat = 0 then 1 else 0

/-- The complementary honest party is not in `{twoPartyCorruptParty P strat}`. -/
theorem twoPartyHonestParty_notMem_singleton {r : ℕ} (P : TwoPartyCoinFlip.{0, 0} r)
    (strat : AbortStrategy r) :
    twoPartyHonestParty P strat ∉ ({twoPartyCorruptParty P strat} : Finset (Fin 2)) := by
  simp only [twoPartyHonestParty, Finset.mem_singleton]
  generalize twoPartyCorruptParty P strat = c
  fin_cases c <;> decide

/-- **Non-aborting** two-party fail-stop `BlamedRealModel` induced by `P : TwoPartyCoinFlip r`:
honest parties always output a bit (falling back to their backup table on early abort, never
outputting `⊥`), while an adversary controlling `C` executes either the honest run (`none`) or any
`AbortStrategy r` whose corrupt party belongs to `C`. -/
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

/-- **Cleve two-party `Game.guessingAdvantage` lower bound** (`ℝ≥0`): for every `r`-message
two-party coin flip `P`, some fail-stop `AbortStrategy r` induces a post-abort honest bit game
with `Game.guessingAdvantage ≥ (1 / 2 - P.disagreeProb) / (2 * r + 1)`. -/
theorem cleve_twoParty_guessingAdvantage_ge {r : ℕ} (P : TwoPartyCoinFlip.{0, 0} r) :
    ∃ strat : AbortStrategy r,
      (1 / 2 - P.disagreeProb) / (2 * r + 1 : ℝ) ≤
        (Game.guessingAdvantage (P.jointCoins.map (P.abortOut strat)) : ℝ) := by
  obtain ⟨strat, hstrat⟩ := cleve_exists_half_biasing_abort P
  refine ⟨strat, ?_⟩
  rw [Game.coe_guessingAdvantage]
  have hsucc : (Game.succProbability (P.jointCoins.map (P.abortOut strat)) : ℝ) =
      P.abortProb strat := by
    rw [← prob_map_abortOut_eq P strat]
    rfl
  rwa [hsucc]

private theorem prob_twoPartyFailStop_true {r : ℕ} (P : TwoPartyCoinFlip.{0, 0} r)
    {C : Finset (Fin 2)} (strat : AbortStrategy r) (hadm : twoPartyCorruptParty P strat ∈ C)
    (h : Fin 2) (hh : h ∉ C) :
    Pr[(twoPartyFailStopRealModel P).toRealModel.exec (C := C) (some ⟨strat, hadm⟩) (fun _ => ()),
        {o | o.honestOut h hh = some true}] = P.abortProb strat := by
  rw [← prob_map_abortOut_eq P strat]
  let A : (twoPartyFailStopRealModel P).toRealModel.Adv C := some ⟨strat, hadm⟩
  let μ := (twoPartyFailStopRealModel P).toRealModel.exec A (fun _ => ())
  have hmem : μ.toOuterMeasure {o | o.honestOut h hh = some true} =
      (μ.map fun o => decide (o.honestOut h hh = some true)) true :=
    (Cslib.Probability.PMF.map_decide_apply_true μ _).symm
  have hmap : μ.map (fun o => decide (o.honestOut h hh = some true)) =
      P.jointCoins.map (P.abortOut strat) := by
    simp only [μ, A, BlamedRealModel.toRealModel, twoPartyFailStopRealModel, PMF.map_comp,
      Function.comp_def]
    refine congrArg (fun f => P.jointCoins.map f) (funext fun c => ?_)
    cases P.abortOut strat c <;> rfl
  change (μ.toOuterMeasure {o | o.honestOut h hh = some true}).toReal = _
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
  have hE := (hS (fun _ => ())).map IdentifiableAbortOutcome.outcome
    {o | o.honestOut h hh = some true}
  have hideal : Pr[(idealGOD (coinFlipFunctionality 2) {c} S (fun _ => ())).map
      IdentifiableAbortOutcome.outcome, {o | o.honestOut h hh = some true}] = 1 / 2 := by
    have hpre : ((idealGOD (coinFlipFunctionality 2) {c} S (fun _ => ())).map
        IdentifiableAbortOutcome.outcome).toOuterMeasure {o | o.honestOut h hh = some true} =
        (idealGOD (coinFlipFunctionality 2) {c} S (fun _ => ())).toOuterMeasure
          {o | o.outcome.honestOut h hh = some true} :=
      PMF.toOuterMeasure_map_apply _ _ _
    exact (congrArg ENNReal.toReal hpre).trans (prob_idealGOD_coinFlip_true S h hh)
  rw [hideal] at hE
  have hreal := prob_twoPartyFailStop_true P strat hadm h hh
  change |Pr[(twoPartyFailStopRealModel P).toRealModel.exec (C := {c}) (some ⟨strat, hadm⟩)
      (fun _ => ()), {o | o.honestOut h hh = some true}] - 1 / 2| ≤ (ε : ℝ) at hE
  rw [hreal] at hE
  exact hstrat.trans hE

/-- **Cleve GOD impossibility (two-party)**: no `r`-message two-party coin-flipping protocol with
disagreement `P.disagreeProb` achieves `GuaranteedOutputDelivery 1 ε` for
`ε < (1 / 2 - P.disagreeProb) / (2 * r + 1)`. -/
theorem not_god_twoPartyCoinFlip {r : ℕ} (P : TwoPartyCoinFlip.{0, 0} r) {ε : ℝ≥0}
    (hε : (ε : ℝ) < (1 / 2 - P.disagreeProb) / (2 * r + 1 : ℝ)) :
    ¬ GuaranteedOutputDelivery 1 ε (twoPartyFailStopRealModel P) (coinFlipFunctionality 2) :=
  fun hgod => not_le_of_gt hε (cleve_twoParty_god_bias_lower_bound P hgod)

/-- Any **non-aborting** two-party fail-stop coin-flipping protocol (`twoPartyFailStopRealModel P`)
achieving `PlainFairSecurity 1 ε` must have `(1 / 2 - P.disagreeProb) / (2 * r + 1) ≤ (3 / 2) * ε`.
-/
theorem cleve_twoParty_nonAbortingFair_bias_lower_bound {r : ℕ} (P : TwoPartyCoinFlip.{0, 0} r)
    {ε : ℝ≥0}
    (hfair : PlainFairSecurity 1 ε (twoPartyFailStopRealModel P).toRealModel
      (coinFlipFunctionality 2)) :
    (1 / 2 - P.disagreeProb) / (2 * r + 1 : ℝ) ≤ (3 / 2 : ℝ) * (ε : ℝ) := by
  obtain ⟨strat, hstrat⟩ := cleve_exists_half_biasing_abort P
  let c := twoPartyCorruptParty P strat
  let h := twoPartyHonestParty P strat
  have hh : h ∉ ({c} : Finset (Fin 2)) := twoPartyHonestParty_notMem_singleton P strat
  have hadm : twoPartyCorruptParty P strat ∈ ({c} : Finset (Fin 2)) := Finset.mem_singleton_self c
  let A : (twoPartyFailStopRealModel P).toRealModel.Adv {c} := some ⟨strat, hadm⟩
  obtain ⟨S, hS⟩ := hfair {c} (by simp) A
  let μR := (twoPartyFailStopRealModel P).toRealModel.exec A (fun _ => ())
  let μI := idealFair (coinFlipFunctionality 2) {c} S (fun _ => ())
  have hrealNone : Pr[μR, {o | o.honestOut h hh = none}] = 0 := by
    have hz : μR.toOuterMeasure {o | o.honestOut h hh = none} = 0 :=
      Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun o ho hmem => by
        supp_cases ho [μR, A, BlamedRealModel.toRealModel, twoPartyFailStopRealModel]
        change some _ = none at hmem
        cases hmem
    simp [hz]
  have hE1 := hS (fun _ => ()) {o | o.honestOut h hh = some true}
  have hE2 := hS (fun _ => ()) {o | o.honestOut h hh = none}
  rw [prob_twoPartyFailStop_true P strat hadm h hh] at hE1
  rw [hrealNone, zero_sub, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg] at hE2
  have hidealTrue := prob_idealFair_coinFlip_true S h hh
  have hmid : |Pr[μI, {o | o.honestOut h hh = some true}] - 1 / 2| =
      Pr[μI, {o | o.honestOut h hh = none}] / 2 := by
    rw [hidealTrue]
    have hnn : 0 ≤ Pr[μI, {o | o.honestOut h hh = none}] := ENNReal.toReal_nonneg
    rw [show (1 - Pr[μI, {o | o.honestOut h hh = none}]) / 2 - 1 / 2 =
      -(Pr[μI, {o | o.honestOut h hh = none}] / 2) by ring, abs_neg,
      abs_of_nonneg (by linarith)]
  have htri := abs_sub_le (P.abortProb strat) Pr[μI, {o | o.honestOut h hh = some true}] (1 / 2)
  linarith

/-- **Cleve non-aborting fairness impossibility (two-party)**: no non-aborting `r`-message
fail-stop two-party coin-flipping protocol achieves `PlainFairSecurity 1 ε` (nor
`DetectableFairSecurity 1 ε`) when `(3 / 2) * ε < (1 / 2 - P.disagreeProb) / (2 * r + 1)`. -/
theorem not_nonAbortingFair_twoPartyCoinFlip {r : ℕ} (P : TwoPartyCoinFlip.{0, 0} r) {ε : ℝ≥0}
    (hε : (3 / 2 : ℝ) * (ε : ℝ) < (1 / 2 - P.disagreeProb) / (2 * r + 1 : ℝ)) :
    ¬ PlainFairSecurity 1 ε (twoPartyFailStopRealModel P).toRealModel (coinFlipFunctionality 2) ∧
      ¬ DetectableFairSecurity 1 ε (twoPartyFailStopRealModel P) (coinFlipFunctionality 2) :=
  let hplain : ¬ PlainFairSecurity 1 ε (twoPartyFailStopRealModel P).toRealModel
      (coinFlipFunctionality 2) := fun hfair =>
    not_le_of_gt hε (cleve_twoParty_nonAbortingFair_bias_lower_bound P hfair)
  ⟨hplain, fun hdet => hplain hdet.toPlainFairSecurity⟩

/-! ### 3. Multiparty Representative-Party Fail-Stop Cleve Barrier -/

/-- **Non-aborting representative-party fail-stop projection model** induced by an `m`-party plain
point-to-point protocol `proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool)`
with quit messages `q` under the balanced partition `halfSide m` (`m ≥ 2`). In the fail-stop branch
`some ⟨strat, _⟩`, this model projects every honest slot to the representative honest party's
fail-stop output `protocolOutFailStop` monitored by `CleveMultiparty.mpc_cleve_half_corrupt_bias`.
-/
@[expose] noncomputable def multipartyRepFailStopRealModel {m : ℕ} (hm : 2 ≤ m)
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

private theorem prob_multipartyRepFailStop_true {m : ℕ} (hm : 2 ≤ m)
    {sc : Schedule m noOracleSpec} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) (strat : AbortStrategy sc.length)
    (h : Fin m) (hh : h ∉ strat.corruptCoalition (halfSide m)) :
    let rep₀ : Fin m := ⟨0, by omega⟩
    let rep₁ : Fin m := ⟨(m + 1) / 2, by omega⟩
    let hrep₀ : halfSide m rep₀ = 0 := by
      simp only [halfSide, rep₀, ite_eq_left_iff, not_lt]; omega
    let hrep₁ : halfSide m rep₁ = 1 := by simp [halfSide, rep₁]
    Pr[(multipartyRepFailStopRealModel hm proto q).toRealModel.exec
        (C := strat.corruptCoalition (halfSide m)) (some ⟨strat, rfl⟩) (fun _ => ()),
        {o | o.honestOut h hh = some true}] =
      Pr[(ProbComp.eval (OracleComp.pi proto.sampleCoins)).map
        fun coins =>
          protocolOutFailStop proto q (halfSide m) rep₀ hrep₀ rep₁ hrep₁ strat coins] := by
  intro rep₀ rep₁ hrep₀ hrep₁
  let A : (multipartyRepFailStopRealModel hm proto q).toRealModel.Adv
      (strat.corruptCoalition (halfSide m)) := some ⟨strat, rfl⟩
  let μR := (multipartyRepFailStopRealModel hm proto q).toRealModel.exec A (fun _ => ())
  have hmem : μR.toOuterMeasure {o | o.honestOut h hh = some true} =
      (μR.map fun o => decide (o.honestOut h hh = some true)) true :=
    (Cslib.Probability.PMF.map_decide_apply_true μR _).symm
  have hmap : μR.map (fun o => decide (o.honestOut h hh = some true)) =
      (ProbComp.eval (OracleComp.pi proto.sampleCoins)).map
        (fun coins =>
          protocolOutFailStop proto q (halfSide m) rep₀ hrep₀ rep₁ hrep₁ strat coins) := by
    simp only [μR, A, BlamedRealModel.toRealModel, multipartyRepFailStopRealModel, PMF.map_comp,
      Function.comp_def]
    refine congrArg (fun f => (ProbComp.eval (OracleComp.pi proto.sampleCoins)).map f)
      (funext fun coins => ?_)
    cases protocolOutFailStop proto q (halfSide m) rep₀ hrep₀ rep₁ hrep₁ strat coins <;> rfl
  change (μR.toOuterMeasure {o | o.honestOut h hh = some true}).toReal = _
  rw [hmem, hmap]

/-- **Cleve dishonest-majority GOD impossibility (multiparty representative projection)**: for
`m ≥ 2` parties and any dishonest-majority corruption threshold `k ≥ ⌈m / 2⌉ = (m + 1) / 2`, no
`sc.length`-message point-to-point protocol achieves `GuaranteedOutputDelivery k ε` on
`multipartyRepFailStopRealModel` when `ε < (agree - 1 / 2) / (2 * sc.length + 1)`. -/
theorem cleve_multiparty_dishonestMajority_god_impossibility {m : ℕ} (hm : 2 ≤ m)
    {sc : Schedule m noOracleSpec} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) {k : ℕ} (hk : (m + 1) / 2 ≤ k) {ε : ℝ≥0}
    (hε : (ε : ℝ) < (multipartyAgreeProb hm proto - 1 / 2) / (2 * sc.length + 1 : ℝ)) :
    ¬ GuaranteedOutputDelivery k ε (multipartyRepFailStopRealModel hm proto q)
      (coinFlipFunctionality m) := by
  intro hgod
  obtain ⟨strat, hcard, hrepNotMem, hbias⟩ := mpc_cleve_half_corrupt_bias hm proto q
  let C := strat.corruptCoalition (halfSide m)
  let rep₀ : Fin m := ⟨0, by omega⟩
  let rep₁ : Fin m := ⟨(m + 1) / 2, by omega⟩
  let h := strat.honestRep (halfSide m) rep₀ rep₁
  obtain ⟨S, hS⟩ := hgod C (hcard.trans hk) (some ⟨strat, rfl⟩)
  have hE := (hS (fun _ => ())).map IdentifiableAbortOutcome.outcome
    {o | o.honestOut h hrepNotMem = some true}
  have hideal : Pr[(idealGOD (coinFlipFunctionality m) C S (fun _ => ())).map
      IdentifiableAbortOutcome.outcome, {o | o.honestOut h hrepNotMem = some true}] = 1 / 2 := by
    have hpre : ((idealGOD (coinFlipFunctionality m) C S (fun _ => ())).map
        IdentifiableAbortOutcome.outcome).toOuterMeasure
          {o | o.honestOut h hrepNotMem = some true} =
        (idealGOD (coinFlipFunctionality m) C S (fun _ => ())).toOuterMeasure
          {o | o.outcome.honestOut h hrepNotMem = some true} :=
      PMF.toOuterMeasure_map_apply _ _ _
    exact (congrArg ENNReal.toReal hpre).trans (prob_idealGOD_coinFlip_true S h hrepNotMem)
  rw [hideal] at hE
  have hreal := prob_multipartyRepFailStop_true hm proto q strat h hrepNotMem
  change |Pr[(multipartyRepFailStopRealModel hm proto q).toRealModel.exec (C := C)
      (some ⟨strat, rfl⟩) (fun _ => ()), {o | o.honestOut h hrepNotMem = some true}] - 1 / 2| ≤
      (ε : ℝ) at hE
  rw [hreal] at hE
  have hle : (multipartyAgreeProb hm proto - 1 / 2) / (2 * sc.length + 1 : ℝ) ≤ (ε : ℝ) :=
    hbias.trans hE
  linarith

/-- **Cleve dishonest-majority non-aborting fairness impossibility (multiparty representative
projection)**: for `m ≥ 2` and `k ≥ (m + 1) / 2`, no non-aborting fail-stop point-to-point protocol
achieves `PlainFairSecurity k ε` (nor `DetectableFairSecurity k ε`) on
`multipartyRepFailStopRealModel` when `(3 / 2) * ε < (agree - 1 / 2) / (2 * sc.length + 1)`. -/
theorem cleve_multiparty_dishonestMajority_nonAbortingFair_impossibility {m : ℕ} (hm : 2 ≤ m)
    {sc : Schedule m noOracleSpec} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) {k : ℕ} (hk : (m + 1) / 2 ≤ k) {ε : ℝ≥0}
    (hε : (3 / 2 : ℝ) * (ε : ℝ) <
      (multipartyAgreeProb hm proto - 1 / 2) / (2 * sc.length + 1 : ℝ)) :
    ¬ PlainFairSecurity k ε (multipartyRepFailStopRealModel hm proto q).toRealModel
        (coinFlipFunctionality m) ∧
      ¬ DetectableFairSecurity k ε (multipartyRepFailStopRealModel hm proto q)
        (coinFlipFunctionality m) := by
  have hplain : ¬ PlainFairSecurity k ε (multipartyRepFailStopRealModel hm proto q).toRealModel
      (coinFlipFunctionality m) := by
    intro hfair
    obtain ⟨strat, hcard, hrepNotMem, hbias⟩ := mpc_cleve_half_corrupt_bias hm proto q
    let C := strat.corruptCoalition (halfSide m)
    let rep₀ : Fin m := ⟨0, by omega⟩
    let rep₁ : Fin m := ⟨(m + 1) / 2, by omega⟩
    let h := strat.honestRep (halfSide m) rep₀ rep₁
    let A : (multipartyRepFailStopRealModel hm proto q).toRealModel.Adv C := some ⟨strat, rfl⟩
    obtain ⟨S, hS⟩ := hfair C (hcard.trans hk) A
    let μR := (multipartyRepFailStopRealModel hm proto q).toRealModel.exec A (fun _ => ())
    let μI := idealFair (coinFlipFunctionality m) C S (fun _ => ())
    have hrealNone : Pr[μR, {o | o.honestOut h hrepNotMem = none}] = 0 := by
      have hz : μR.toOuterMeasure {o | o.honestOut h hrepNotMem = none} = 0 :=
        Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun o ho hmem => by
          supp_cases ho [μR, A, BlamedRealModel.toRealModel, multipartyRepFailStopRealModel]
          change some _ = none at hmem
          cases hmem
      simp [hz]
    have hE1 := hS (fun _ => ()) {o | o.honestOut h hrepNotMem = some true}
    have hE2 := hS (fun _ => ()) {o | o.honestOut h hrepNotMem = none}
    rw [prob_multipartyRepFailStop_true hm proto q strat h hrepNotMem] at hE1
    rw [hrealNone, zero_sub, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg] at hE2
    have hidealTrue := prob_idealFair_coinFlip_true S h hrepNotMem
    have hmid : |Pr[μI, {o | o.honestOut h hrepNotMem = some true}] - 1 / 2| =
        Pr[μI, {o | o.honestOut h hrepNotMem = none}] / 2 := by
      rw [hidealTrue]
      have hnn : 0 ≤ Pr[μI, {o | o.honestOut h hrepNotMem = none}] := ENNReal.toReal_nonneg
      rw [show (1 - Pr[μI, {o | o.honestOut h hrepNotMem = none}]) / 2 - 1 / 2 =
        -(Pr[μI, {o | o.honestOut h hrepNotMem = none}] / 2) by ring, abs_neg,
        abs_of_nonneg (by linarith)]
    have htri := abs_sub_le
      Pr[(ProbComp.eval (OracleComp.pi proto.sampleCoins)).map
        fun coins => protocolOutFailStop proto q (halfSide m) rep₀
          (by simp only [halfSide, rep₀, ite_eq_left_iff, not_lt]; omega)
          rep₁ (by simp [halfSide, rep₁]) strat coins]
      Pr[μI, {o | o.honestOut h hrepNotMem = some true}] (1 / 2)
    have hbound : (multipartyAgreeProb hm proto - 1 / 2) / (2 * sc.length + 1 : ℝ) ≤
        (3 / 2 : ℝ) * (ε : ℝ) := by
      change (multipartyAgreeProb hm proto - 1 / 2) / (2 * sc.length + 1 : ℝ) ≤ _ at hbias
      linarith
    linarith
  exact ⟨hplain, fun hdet => hplain hdet.toPlainFairSecurity⟩

/-- Explicit `n = 2 * t` (`t`-corruption) specialization of Cleve's dishonest-majority GOD
impossibility. -/
theorem cleve_two_t_dishonestMajority_god_impossibility {t : ℕ} (ht : 1 ≤ t)
    {sc : Schedule (2 * t) noOracleSpec} {Coins : Fin (2 * t) → Type}
    (proto : Protocol (2 * t) noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) {ε : ℝ≥0}
    (hε : (ε : ℝ) < (multipartyAgreeProb (by omega) proto - 1 / 2) / (2 * sc.length + 1 : ℝ)) :
    ¬ GuaranteedOutputDelivery t ε (multipartyRepFailStopRealModel (by omega) proto q)
      (coinFlipFunctionality (2 * t)) :=
  cleve_multiparty_dishonestMajority_god_impossibility (by omega) proto q (by omega) hε

/-! ### 4. Genuine `F_Com`-Hybrid Commit-and-Reveal Coin Flipping with Identifiable Abort -/

/-- Convert a Boolean to `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
@[expose] def zmod2OfBool (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Convert `ZMod 2` to a Boolean (`1 ↦ true`, `0 ↦ false`). -/
@[expose] def boolOfZMod2 (z : ZMod 2) : Bool := decide (z = 1)

/-- Round-trip `boolOfZMod2 (zmod2OfBool b) = b`. -/
@[simp, scoped grind =]
theorem boolOfZMod2_zmod2OfBool (b : Bool) : boolOfZMod2 (zmod2OfBool b) = b := by
  cases b <;> decide

/-- Round-trip `zmod2OfBool (boolOfZMod2 z) = z`. -/
@[simp, scoped grind =]
theorem zmod2OfBool_boolOfZMod2 (z : ZMod 2) : zmod2OfBool (boolOfZMod2 z) = z := by
  have hz : z = 0 ∨ z = 1 := by
    have hlt : z.val < 2 := z.isLt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
    · left; exact Fin.ext (Nat.lt_one_iff.mp h0)
    · right; exact Fin.ext h1
  rcases hz with rfl | rfl <;> rfl

/-- XOR parity of an `m`-party bit vector `b : Fin m → Bool`. -/
@[expose] def xorBits {m : ℕ} (b : Fin m → Bool) : Bool :=
  boolOfZMod2 (∑ i : Fin m, zmod2OfBool (b i))

/-- **Purely public** reveal-to-outcome and blame function for the `F_Com`-hybrid commit-and-reveal
`m`-party coin-flipping protocol (zero coalition `C` and zero adversary `A` parameters):
if every party `i : Fin m` validly opens its committed bit (`(reveals i).isSome`), all parties
receive `some (xorBits ...)` with `blame = none`; otherwise all parties abort and unanimously blame
the least party index `j* : Fin m` with `reveals j* = none`. -/
@[expose] def fComCoinFlipDecision {m : ℕ} (reveals : Fin m → Option Bool) :
    Option Bool × Option (Fin m) :=
  if h : ∀ i : Fin m, (reveals i).isSome then
    (some (xorBits fun i => (reveals i).get (h i)), none)
  else
    let bad : Finset (Fin m) := Finset.univ.filter fun i => (reveals i).isNone
    if hbad : bad.Nonempty then (none, some (bad.min' hbad)) else (none, none)

/-- Two-phase rushing adversary for the `F_Com`-hybrid commit-and-reveal `m`-party coin-flipping
protocol:
1. `commit`: commits corrupt parties' bits `(j : C) → Bool` to `F_Com` **before** observing any
   honest party's bit (locked by ideal commitment hiding/binding).
2. `decideOpen`: after observing all honest parties' revealed bits `(i ∉ C ↦ b_i)` and its own
   committed bits `b_C`, chooses for each `j ∈ C` whether `F_Com` validly opens `some (b_C j)`
   (`true`) or aborts / fails opening to `none` (`false`). -/
structure FComCoinFlipAdversary (m : ℕ) (C : Finset (Fin m)) where
  /-- Phase 1: commit corrupt bits into `F_Com` independently of honest randomness. -/
  commit : PMF ((j : C) → Bool)
  /-- Phase 2 (rushing): given corrupt commitments and honest openings, choose which corrupt
  parties validly open (`true`) vs. abort (`false`). -/
  decideOpen : ((j : C) → Bool) → ({i : Fin m // i ∉ C} → Bool) → PMF ((j : C) → Bool)

/-- Honest (non-aborting) adversary for `FComCoinFlipAdversary`: commits uniform bits and always
opens validly. -/
@[expose] noncomputable def FComCoinFlipAdversary.honest (m : ℕ) (C : Finset (Fin m)) :
    FComCoinFlipAdversary m C where
  commit := PMF.uniformOfFintype ((j : C) → Bool)
  decideOpen _ _ := PMF.pure (fun _ => true)

/-- Public broadcast reveal vector produced by combining corrupt commitments/openings with faithful
honest openings. -/
@[expose] def fComReveals {m : ℕ} {C : Finset (Fin m)} (bC : (j : C) → Bool)
    (bH : {i : Fin m // i ∉ C} → Bool) (openOk : (j : C) → Bool) : Fin m → Option Bool :=
  fun i => if hi : i ∈ C then (if openOk ⟨i, hi⟩ then some (bC ⟨i, hi⟩) else none)
    else some (bH ⟨i, hi⟩)

/-- **Genuine `F_Com`-hybrid `m`-party commit-and-reveal coin-flipping protocol**:
all `m` parties commit uniform bits into `F_Com`, honest parties open faithfully, the rushing
corrupt coalition chooses which corrupt commitments open validly, and all parties compute their
output and blame via the purely public function `fComCoinFlipDecision reveals`. Whenever
`C.Nonempty`, the adversary's output (`AdvOut`) records the entire public broadcast reveal vector
`some reveals` (and `none` when `C = ∅`, since an empty coalition has no party view). -/
@[expose] noncomputable def fComCoinFlipRealModel (m : ℕ) :
    BlamedRealModel.{0} (Fin m) (fun _ => Unit) (fun _ => Bool) where
  Adv C := FComCoinFlipAdversary m C
  AdvOut _ := Option (Fin m → Option Bool)
  exec {C} A _ :=
    A.commit.bind fun bC =>
      (PMF.uniformOfFintype ({i : Fin m // i ∉ C} → Bool)).bind fun bH =>
        (A.decideOpen bC bH).map fun openOk =>
          let reveals := fComReveals bC bH openOk
          let dec := fComCoinFlipDecision reveals
          ⟨⟨fun _ _ => dec.1, if C.Nonempty then some reveals else none⟩, dec.2⟩

/-- Purely public blame check never accuses any honest party (`i ∉ C`): honest parties open validly
to `some (bH ⟨i, hi⟩)`, so any blamed index belongs to `C`. -/
theorem fComCoinFlipDecision_blame_mem {m : ℕ} {C : Finset (Fin m)} (bC : (j : C) → Bool)
    (bH : {i : Fin m // i ∉ C} → Bool) (openOk : (j : C) → Bool) {cheater : Fin m}
    (h : (fComCoinFlipDecision (fComReveals bC bH openOk)).2 = some cheater) : cheater ∈ C := by
  unfold fComCoinFlipDecision at h
  by_cases hall : ∀ i : Fin m, (fComReveals bC bH openOk i).isSome
  · simp [dite_eq_left hall] at h
  · rw [dite_eq_right hall] at h
    dsimp only at h
    by_cases hbad : (Finset.univ.filter fun i => (fComReveals bC bH openOk i).isNone).Nonempty
    · rw [dite_eq_left hbad] at h
      have hEq : cheater = (Finset.univ.filter fun i =>
          (fComReveals bC bH openOk i).isNone).min' hbad := (Option.some.inj h).symm
      have hmem := Finset.min'_mem _ hbad
      rw [← hEq, Finset.mem_filter] at hmem
      by_contra hnot
      simp [fComReveals, hnot] at hmem
    · rw [dite_eq_right hbad] at h
      cases h

/-- **Honest completeness (`Pr = 1`)** of the `F_Com`-hybrid coin-flipping protocol: when all
parties open faithfully, every honest party receives a bit and `blame = none` with probability `1`.
-/
theorem fComCoinFlip_honest_complete_prob (m : ℕ) (C : Finset (Fin m)) :
    Pr[(fComCoinFlipRealModel m).exec (FComCoinFlipAdversary.honest m C) (fun _ => ()),
        {o | o.Delivered}] = 1 := by
  let μ := (fComCoinFlipRealModel m).exec (FComCoinFlipAdversary.honest m C) (fun _ => ())
  have hall : ∀ o ∈ μ.support, o.Delivered := by
    intro o ho
    supp_cases ho [μ, fComCoinFlipRealModel, FComCoinFlipAdversary.honest]
    rename_i bC bH
    have hsome : ∀ i : Fin m, (fComReveals bC bH (fun _ => true) i).isSome := fun i => by
      by_cases hi : i ∈ C <;> simp [fComReveals, hi]
    simp only [fComCoinFlipDecision, dite_eq_left hsome, IdentifiableAbortOutcome.Delivered,
      ExecutionOutcome.Delivered]
    exact ⟨fun _ _ => rfl, trivial⟩
  have hto : μ.toOuterMeasure {o | o.Delivered} = 1 := by
    rw [PMF.toOuterMeasure_apply]
    have hcongr : (∑' o, {o | o.Delivered}.indicator μ o) = ∑' o, μ o :=
      tsum_congr fun o => by
        by_cases hm : μ o = 0
        · by_cases hmem : o.Delivered <;> simp [Set.indicator, hmem, hm]
        · exact Set.indicator_of_mem (hall o ((PMF.mem_support_iff μ o).mpr hm)) _
    rw [hcongr, μ.tsum_coe]
  change (μ.toOuterMeasure {o | o.Delivered}).toReal = 1
  rw [hto, ENNReal.toReal_one]

/-- **Deterministic zero false accusation (`Pr = 0`)** of the `F_Com`-hybrid coin-flipping protocol:
for every coalition `C` and every rushing adversary `A`, no honest party is ever falsely accused. -/
theorem fComCoinFlip_noFalseAccusation_prob (m : ℕ) (C : Finset (Fin m))
    (A : FComCoinFlipAdversary m C) :
    Pr[(fComCoinFlipRealModel m).exec A (fun _ => ()), {o | ¬ o.NoFalseAccusation}] = 0 := by
  have hz : ((fComCoinFlipRealModel m).exec A (fun _ => ())).toOuterMeasure
      {o | ¬ o.NoFalseAccusation} = 0 := by
    refine Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun o ho hbad => hbad ?_
    supp_cases ho [fComCoinFlipRealModel]
    exact fun cheater hc => fComCoinFlipDecision_blame_mem _ _ _ hc
  change (((fComCoinFlipRealModel m).exec A (fun _ => ())).toOuterMeasure _).toReal = 0
  rw [hz, ENNReal.toReal_zero]

private def combineBits {m : ℕ} {C : Finset (Fin m)} (bC : (j : C) → Bool)
    (bH : {i : Fin m // i ∉ C} → Bool) : Fin m → Bool :=
  fun i => if hi : i ∈ C then bC ⟨i, hi⟩ else bH ⟨i, hi⟩

private theorem sum_zmod2_split {m : ℕ} {C : Finset (Fin m)} (i₀ : {i : Fin m // i ∉ C})
    (bC : (j : C) → Bool) (bH : {i : Fin m // i ∉ C} → Bool) :
    (∑ i : Fin m, zmod2OfBool (combineBits bC bH i)) =
      (∑ j : C, zmod2OfBool (bC j)) +
        (∑ j : {i : Fin m // i ∉ C ∧ i ≠ i₀.val}, zmod2OfBool (bH ⟨j.val, j.property.1⟩)) +
        zmod2OfBool (bH i₀) := by
  let f : Fin m → ZMod 2 := fun i => zmod2OfBool (combineBits bC bH i)
  have h1 : (∑ i : Fin m, f i) =
      (∑ i ∈ C, f i) + (∑ i ∈ Finset.univ.filter (fun i => i ∉ C), f i) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ C) f]
    congr 1
    exact Finset.sum_congr (by ext x; simp) fun _ _ => rfl
  have hC : (∑ i ∈ C, f i) = ∑ j : C, zmod2OfBool (bC j) := by
    rw [← Finset.sum_coe_sort C f]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [f, combineBits, j.property]
  have hmem₀ : i₀.val ∈ Finset.univ.filter (fun i : Fin m => i ∉ C) := by
    simp [i₀.property]
  have hH : (∑ i ∈ Finset.univ.filter (fun i => i ∉ C), f i) =
      (∑ j : {i : Fin m // i ∉ C ∧ i ≠ i₀.val}, zmod2OfBool (bH ⟨j.val, j.property.1⟩)) +
        zmod2OfBool (bH i₀) := by
    rw [← Finset.add_sum_erase _ f hmem₀, add_comm]
    congr 1
    · have herase : (Finset.univ.filter fun i : Fin m => i ∉ C).erase i₀.val =
          Finset.univ.filter fun i : Fin m => i ∉ C ∧ i ≠ i₀.val := by
        ext x; simp [and_comm]
      rw [herase, ← Finset.sum_coe_sort (Finset.univ.filter fun i : Fin m => i ∉ C ∧ i ≠ i₀.val) f]
      refine Finset.sum_equiv (Equiv.subtypeEquivRight fun x => by simp)
        (fun _ => by simp) (fun j _ => ?_)
      simp [f, combineBits, (Finset.mem_filter.mp j.property).2.1]
    · simp [f, combineBits, i₀.property]
  rw [h1, hC, hH, add_assoc]

private def programHonestBitsTo {m : ℕ} {C : Finset (Fin m)} (i₀ : {i : Fin m // i ∉ C})
    (bC : (j : C) → Bool) (p : ({i : Fin m // i ∉ C ∧ i ≠ i₀.val} → Bool) × Bool) :
    {i : Fin m // i ∉ C} → Bool := fun ⟨i, hi⟩ =>
  if h : i = i₀.val then
    boolOfZMod2 (zmod2OfBool p.2 - (∑ j : C, zmod2OfBool (bC j)) -
      ∑ j : {k : Fin m // k ∉ C ∧ k ≠ i₀.val}, zmod2OfBool (p.1 j))
  else
    p.1 ⟨i, hi, h⟩

private theorem programHonestBits_left_inv {m : ℕ} {C : Finset (Fin m)}
    (i₀ : {i : Fin m // i ∉ C}) (bC : (j : C) → Bool)
    (p : ({i : Fin m // i ∉ C ∧ i ≠ i₀.val} → Bool) × Bool) :
    (fun ⟨i, hi, _⟩ => programHonestBitsTo i₀ bC p ⟨i, hi⟩,
      xorBits (combineBits bC (programHonestBitsTo i₀ bC p))) = p := by
  rcases p with ⟨bRest, y⟩
  ext j
  · simp [programHonestBitsTo, j.property.2]
  · dsimp only [xorBits]
    rw [sum_zmod2_split i₀ bC]
    have hrest :
        (∑ j : {i : Fin m // i ∉ C ∧ i ≠ i₀.val},
          zmod2OfBool (programHonestBitsTo i₀ bC (bRest, y) ⟨j.val, j.property.1⟩)) =
        ∑ j : {i : Fin m // i ∉ C ∧ i ≠ i₀.val}, zmod2OfBool (bRest j) :=
      Finset.sum_congr rfl fun j _ => by simp [programHonestBitsTo, j.property.2]
    rw [hrest]
    simp only [programHonestBitsTo, ↓reduceDIte, zmod2OfBool_boolOfZMod2]
    have hring : (∑ j : C, zmod2OfBool (bC j)) +
        (∑ j : {i : Fin m // i ∉ C ∧ i ≠ i₀.val}, zmod2OfBool (bRest j)) +
        (zmod2OfBool y - (∑ j : C, zmod2OfBool (bC j)) -
          ∑ j : {i : Fin m // i ∉ C ∧ i ≠ i₀.val}, zmod2OfBool (bRest j)) = zmod2OfBool y := by
      ring
    rw [hring, boolOfZMod2_zmod2OfBool]

private theorem programHonestBits_right_inv {m : ℕ} {C : Finset (Fin m)}
    (i₀ : {i : Fin m // i ∉ C}) (bC : (j : C) → Bool) (bH : {i : Fin m // i ∉ C} → Bool) :
    programHonestBitsTo i₀ bC
      (fun ⟨i, hi, _⟩ => bH ⟨i, hi⟩, xorBits (combineBits bC bH)) = bH := by
  funext ⟨i, hi⟩
  by_cases h : i = i₀.val
  · subst h
    simp only [programHonestBitsTo, ↓reduceDIte, xorBits, zmod2OfBool_boolOfZMod2]
    rw [sum_zmod2_split i₀ bC bH]
    have hring : (∑ j : C, zmod2OfBool (bC j)) +
        (∑ j : {i : Fin m // i ∉ C ∧ i ≠ i₀.val}, zmod2OfBool (bH ⟨j.val, j.property.1⟩)) +
        zmod2OfBool (bH i₀) - (∑ j : C, zmod2OfBool (bC j)) -
        (∑ j : {i : Fin m // i ∉ C ∧ i ≠ i₀.val}, zmod2OfBool (bH ⟨j.val, j.property.1⟩)) =
        zmod2OfBool (bH i₀) := by ring
    rw [hring, boolOfZMod2_zmod2OfBool]
  · simp [programHonestBitsTo, h]

private def programHonestBitsEquiv {m : ℕ} {C : Finset (Fin m)} (i₀ : {i : Fin m // i ∉ C})
    (bC : (j : C) → Bool) :
    (({i : Fin m // i ∉ C ∧ i ≠ i₀.val} → Bool) × Bool) ≃ ({i : Fin m // i ∉ C} → Bool) where
  toFun := programHonestBitsTo i₀ bC
  invFun bH := (fun ⟨i, hi, _⟩ => bH ⟨i, hi⟩, xorBits (combineBits bC bH))
  left_inv := programHonestBits_left_inv i₀ bC
  right_inv := programHonestBits_right_inv i₀ bC

private theorem xorBits_programHonestBitsEquiv {m : ℕ} {C : Finset (Fin m)}
    (i₀ : {i : Fin m // i ∉ C}) (bC : (j : C) → Bool)
    (bRest : {i : Fin m // i ∉ C ∧ i ≠ i₀.val} → Bool) (y : Bool) :
    xorBits (combineBits bC (programHonestBitsEquiv i₀ bC (bRest, y))) = y :=
  congrArg Prod.snd ((programHonestBitsEquiv i₀ bC).left_inv (bRest, y))

private theorem bind_uniform_programHonestBitsEquiv {m : ℕ} {C : Finset (Fin m)}
    (i₀ : {i : Fin m // i ∉ C}) (bC : (j : C) → Bool) :
    (PMF.uniformOfFintype ({i : Fin m // i ∉ C ∧ i ≠ i₀.val} → Bool)).bind (fun bRest =>
      (PMF.uniformOfFintype Bool).map fun y => programHonestBitsEquiv i₀ bC (bRest, y)) =
      PMF.uniformOfFintype ({i : Fin m // i ∉ C} → Bool) := by
  set e := programHonestBitsEquiv i₀ bC
  ext bH
  rw [PMF.bind_apply, tsum_fintype]
  have hinner : ∀ bRest,
      ((PMF.uniformOfFintype Bool).map fun y => e (bRest, y)) bH =
        if bRest = (e.symm bH).1 then (Fintype.card Bool : ENNReal)⁻¹ else 0 := by
    intro bRest
    rw [PMF.map_apply, tsum_fintype]
    by_cases h1 : bRest = (e.symm bH).1
    · subst h1
      rw [Finset.sum_eq_single (e.symm bH).2]
      · simp [e]
      · intro y _ hne
        have hneq : bH ≠ e ((e.symm bH).1, y) := fun heq => by
          have hinj := e.injective (heq.symm.trans (e.apply_symm_apply bH).symm)
          exact hne (congrArg Prod.snd hinj)
        simp [hneq]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero]
      · simp [h1]
      · intro y _
        have hneq : bH ≠ e (bRest, y) := fun heq => by
          have hinj := e.injective (heq.symm.trans (e.apply_symm_apply bH).symm)
          exact h1 (congrArg Prod.fst hinj)
        simp [hneq]
  simp_rw [hinner, PMF.uniformOfFintype_apply, mul_ite, mul_zero]
  rw [Finset.sum_eq_single (e.symm bH).1]
  · rw [ite_eq_left rfl]
    rw [← ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)), ← Nat.cast_mul, ← Fintype.card_prod,
      Fintype.card_congr e]
  · intro bRest _ hne
    exact ite_eq_right hne
  · intro h
    exact (h (Finset.mem_univ _)).elim

private def fComSimDec {m : ℕ} {C : Finset (Fin m)} (bC : (j : C) → Bool)
    (bH : {i : Fin m // i ∉ C} → Bool) (openOk : (j : C) → Bool) :
    Sum (C × Option (Fin m → Option Bool)) (Option (Fin m → Option Bool)) :=
  let reveals := fComReveals bC bH openOk
  match hdec : (fComCoinFlipDecision reveals).2 with
  | none => .inr (some reveals)
  | some cheater => .inl (⟨cheater, fComCoinFlipDecision_blame_mem bC bH openOk hdec⟩, some reveals)

private theorem fComSimDec_of_none {m : ℕ} {C : Finset (Fin m)} (bC : (j : C) → Bool)
    (bH : {i : Fin m // i ∉ C} → Bool) (openOk : (j : C) → Bool)
    (h : (fComCoinFlipDecision (fComReveals bC bH openOk)).2 = none) :
    fComSimDec bC bH openOk = .inr (some (fComReveals bC bH openOk)) := by
  unfold fComSimDec
  dsimp only
  split <;> simp_all

private theorem fComSimDec_of_some {m : ℕ} {C : Finset (Fin m)} (bC : (j : C) → Bool)
    (bH : {i : Fin m // i ∉ C} → Bool) (openOk : (j : C) → Bool) {c : Fin m}
    (h : (fComCoinFlipDecision (fComReveals bC bH openOk)).2 = some c) :
    fComSimDec bC bH openOk =
      .inl (⟨c, fComCoinFlipDecision_blame_mem bC bH openOk h⟩,
        some (fComReveals bC bH openOk)) := by
  unfold fComSimDec
  dsimp only
  split
  · next hbl => simp [h] at hbl
  · next cheater hbl =>
    have hceq : cheater = c := Option.some.inj (hbl.symm.trans h)
    subst hceq
    rfl

private theorem fComCoinFlipDecision_step {m : ℕ} {C : Finset (Fin m)}
    (i₀ : {i : Fin m // i ∉ C}) (bC : (j : C) → Bool)
    (bRest : {i : Fin m // i ∉ C ∧ i ≠ i₀.val} → Bool) (y : Bool) (openOk : (j : C) → Bool) :
    let bH := programHonestBitsEquiv i₀ bC (bRest, y)
    let reveals := fComReveals bC bH openOk
    let dec := fComCoinFlipDecision reveals
    (⟨⟨fun _ _ => dec.1, some reveals⟩, dec.2⟩ :
        IdentifiableAbortOutcome (Fin m) (fun _ => Bool) C (Option (Fin m → Option Bool))) =
      match fComSimDec bC bH openOk with
      | .inl ⟨cheater, a⟩ => ⟨⟨fun _ _ => none, a⟩, some cheater.val⟩
      | .inr a => ⟨⟨fun _ _ => some y, a⟩, none⟩ := by
  intro bH reveals dec
  by_cases hall : ∀ i : Fin m, (reveals i).isSome
  · have hbits : (fun i => (reveals i).get (hall i)) = combineBits bC bH := by
      funext i
      by_cases hi : i ∈ C
      · have hok : openOk ⟨i, hi⟩ = true := by
          have hs := hall i
          by_cases h1 : openOk ⟨i, hi⟩ = true
          · exact h1
          · simp [reveals, fComReveals, hi, h1] at hs
        simp [reveals, fComReveals, combineBits, hi, hok]
      · simp [reveals, fComReveals, combineBits, hi]
    have hxor : xorBits (fun i => (reveals i).get (hall i)) = y := by
      rw [hbits]
      exact xorBits_programHonestBitsEquiv i₀ bC bRest y
    have hdecEq : dec = (some y, none) := by
      simp [dec, fComCoinFlipDecision, dite_eq_left hall, hxor]
    simp only [fComSimDec_of_none bC bH openOk (congrArg Prod.snd hdecEq), hdecEq]
    rfl
  · have hbad : (Finset.univ.filter fun i => (reveals i).isNone).Nonempty := by
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases hr : reveals i <;> simp_all⟩⟩
    have hdecEq :
        dec = (none, some ((Finset.univ.filter fun i => (reveals i).isNone).min' hbad)) := by
      unfold dec fComCoinFlipDecision
      rw [dite_eq_right hall]
      dsimp only
      rw [dite_eq_left hbad]
    simp only [fComSimDec_of_some bC bH openOk (congrArg Prod.snd hdecEq), hdecEq]
    rfl

private noncomputable def fComEmptySim (m : ℕ) :
    IdentifiableAbortSimulator (Fin m) (fun _ => Unit) (fun _ => Bool) (∅ : Finset (Fin m))
      (Option (Fin m → Option Bool)) where
  State := PUnit
  chooseInput _ := PMF.pure (fun i => (Finset.notMem_empty i.val i.property).elim, ())
  decideOutcome _ _ := PMF.pure (.inr none)

private theorem fComCoinFlip_empty_eq_ideal (m : ℕ)
    (i₀ : {i : Fin m // i ∉ (∅ : Finset (Fin m))}) (A : FComCoinFlipAdversary m ∅)
    (t : Fin m → Unit) :
    (fComCoinFlipRealModel m).exec A t =
      idealIdentifiableAbort (coinFlipFunctionality m) ∅ (fComEmptySim m) t := by
  simp only [fComCoinFlipRealModel, idealIdentifiableAbort, coinFlipFunctionality, fComEmptySim,
    Finset.not_nonempty_empty, ↓reduceIte, pmf_norm]
  refine (congrArg (PMF.bind A.commit) (funext fun bC => ?_)).trans (PMF.bind_const _ _)
  rw [← bind_uniform_programHonestBitsEquiv i₀ bC, PMF.bind_bind]
  refine (congrArg (PMF.bind _) (funext fun bRest => ?_)).trans (PMF.bind_const _ _)
  rw [PMF.bind_map]
  refine congrArg (PMF.bind (PMF.uniformOfFintype Bool)) (funext fun y => ?_)
  dsimp only [Function.comp_def]
  refine (congrArg (PMF.map · _) (funext fun openOk => ?_)).trans (PMF.map_const _ _)
  set bH := programHonestBitsEquiv i₀ bC (bRest, y)
  have hsome : ∀ i : Fin m, (fComReveals bC bH openOk i).isSome := fun i => by simp [fComReveals]
  have hbits : (fun i => (fComReveals bC bH openOk i).get (hsome i)) = combineBits bC bH := by
    funext i
    simp [fComReveals, combineBits]
  have hxor : xorBits (fun i => (fComReveals bC bH openOk i).get (hsome i)) = y := by
    rw [hbits]
    exact xorBits_programHonestBitsEquiv i₀ bC bRest y
  simp [fComCoinFlipDecision, dite_eq_left hsome, hxor]

/-- **Dishonest-majority `F_Com`-hybrid identifiable-abort coin flipping**: unlike non-aborting
plain point-to-point protocols subject to Cleve's barrier, the two-phase `F_Com`-hybrid
commit-and-reveal protocol `fComCoinFlipRealModel m` (with purely public blame
`fComCoinFlipDecision`) achieves exact (`0`-error) dishonest-majority `IdentifiableAbort (m - 1) 0`
and `SecureWithAbort .unanimous (m - 1) 0` for every `m ≥ 1`. -/
theorem fComCoinFlip_identifiableAbort (m : ℕ) [NeZero m] :
    IdentifiableAbort (m - 1) 0 (fComCoinFlipRealModel m) (coinFlipFunctionality m) ∧
      SecureWithAbort .unanimous (m - 1) 0 (fComCoinFlipRealModel m).toRealModel
        (coinFlipFunctionality m) := by
  have hid : IdentifiableAbort (m - 1) 0 (fComCoinFlipRealModel m) (coinFlipFunctionality m) := by
    intro C hC A
    change FComCoinFlipAdversary m C at A
    have hlt : C.card < (Finset.univ : Finset (Fin m)).card := by
      have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
      simpa using Nat.lt_of_le_of_lt hC (Nat.sub_lt hm Nat.one_pos)
    obtain ⟨i₀val, _, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    let i₀ : {i : Fin m // i ∉ C} := ⟨i₀val, hi₀⟩
    by_cases hCne : C.Nonempty
    · let S : IdentifiableAbortSimulator (Fin m) (fun _ => Unit) (fun _ => Bool) C
          (Option (Fin m → Option Bool)) :=
        { State := ((j : C) → Bool) × ({i : Fin m // i ∉ C ∧ i ≠ i₀.val} → Bool)
          chooseInput := fun _ =>
            A.commit.bind fun bC =>
              (PMF.uniformOfFintype ({i : Fin m // i ∉ C ∧ i ≠ i₀.val} → Bool)).map fun bRest =>
                (fun _ => some (), (bC, bRest))
          decideOutcome := fun ⟨bC, bRest⟩ yC =>
            let y := yC ⟨C.min' hCne, C.min'_mem hCne⟩
            let bH := programHonestBitsEquiv i₀ bC (bRest, y)
            (A.decideOpen bC bH).map (fComSimDec bC bH) }
      refine ⟨S, fun _ => ?_⟩
      rw [statDistLe_zero_iff]
      simp only [fComCoinFlipRealModel, idealIdentifiableAbort, coinFlipFunctionality, S, hCne,
        ↓reduceIte, pmf_norm]
      refine congrArg (PMF.bind A.commit) (funext fun bC => ?_)
      rw [← bind_uniform_programHonestBitsEquiv i₀ bC, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun bRest => ?_)
      rw [PMF.bind_map]
      refine congrArg (PMF.bind (PMF.uniformOfFintype Bool)) (funext fun y => ?_)
      simp only [Function.comp_def]
      refine congrArg (PMF.map · _) (funext fun openOk => ?_)
      rw [fComCoinFlipDecision_step i₀ bC bRest y openOk]
      cases fComSimDec bC (programHonestBitsEquiv i₀ bC (bRest, y)) openOk <;> rfl
    · have hempty : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hCne
      subst hempty
      refine ⟨fComEmptySim m, fun t => ?_⟩
      rw [fComCoinFlip_empty_eq_ideal m i₀ A t]
      exact StatDistLe.refl _
  exact ⟨hid, hid.toUnanimousAbort⟩

end Cslib.Crypto.Protocols.MPC.FairnessAndAbort
