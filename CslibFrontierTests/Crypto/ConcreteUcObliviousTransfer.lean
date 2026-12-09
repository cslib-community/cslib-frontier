/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.ObliviousTransferConcrete
import CslibFrontier.Crypto.Protocols.UC.ComposeStep

/-!
# Concrete UC Functionality Tests for `fot`

Private non-vacuity and boundary tests for
`CslibFrontier/Crypto/Protocols/UC/ObliviousTransferConcrete.lean`.
All declarations are `private` so nothing is exported.
-/

set_option linter.privateModule false

namespace Cslib.Crypto.Protocols.UC.Tests.ConcreteUcObliviousTransfer

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal

private theorem closeEval_query_pure {ι α : Type} {E : ι → Type}
    (M : Machine OracleSpec.empty E) {q : ι} {s : M.State} {v : E q × M.State}
    (h : (M.handle q).run s = pure v) (cont : E q → ProbOracleComp E α) :
    Machine.closeEval (M.runFrom (ProbOracleComp.query q >>= cont) s) =
      Machine.closeEval (M.runFrom (cont v.1) v.2) :=
  Machine.closeEval_runFrom_query_pure M q s v.1 v.2 cont (congrArg Machine.closeEval h)

/-! ### Sender privacy (`C = {1}`), leaky break, and unrestricted-`choose` boundary -/

private theorem senderChallengeInput_pair_step :
    OTState.senderChallengeInput (M := Bool) false true 0
        (.sendPair ⟨false, false⟩ ⟨false, true⟩) {} =
      (none, { senderMsgs := some ⟨false, true⟩ }) := rfl

private theorem fot_onBackdoor_pure {M : Type} (q : OTBackdoor) (s : OTState M) :
    ((fot M).onBackdoor q).run s = pure (match q with
      | .query => (.status s.status, s)
      | .deliver => if s.senderMsgs.isSome && s.receiverChoice.isSome && !s.aborted then
          (.ack, { s with delivered := true }) else (.ack, s)
      | .abort => if !s.delivered then (.ack, { s with aborted := true }) else (.ack, s)) := by
  dsimp only [fot, StateT.run]
  cases q <;> simp [apply_ite pure]

private def senderPrivacyEnv :
    Environment 2 (OTSenderChallengeInput Bool) (OTOutput Bool)
      (RoutedNetQ 2 (OTSenderChallengeInput Bool) OTBackdoor)
      (RoutedNetR (OTOutput Bool) OTBackdoorReply) := fun _ _ => do
  let _ ← queryParty 0 (.sendPair ⟨false, false⟩ ⟨false, true⟩)
  let _ ← queryAdv (.inl (1, .choose false))
  let _ ← queryAdv (.inr .deliver)
  let r ← queryAdv (.inl (1, .query))
  return decide (r = .inl (some (.delivered false)))

private theorem senderPrivacyEnv_isQueryBounded (κ : ℕ) (z : List Bool) :
    (senderPrivacyEnv κ z).IsQueryBounded 4 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

private theorem senderPrivacy_corruptReceiver_eval (b : Bool) :
    (exec (fotSenderChallenge Bool false b).toProtocol (dummyAdversary 2 _ _) {(1 : Fin 2)}
      senderPrivacyEnv 1 []).eval = PMF.pure true := by
  have heval0 :
      (exec (fotSenderChallenge Bool false false).toProtocol (dummyAdversary 2 _ _)
        {(1 : Fin 2)} senderPrivacyEnv 1 []).eval = PMF.pure true := by
    let F := fotSenderChallenge Bool false false
    let M := corruptRouter {(1 : Fin 2)} (F.toProtocol 1 {(1 : Fin 2)})
    let s0 : M.State := ({} : OTState Bool)
    let s1 : M.State := { senderMsgs := some ⟨false, false⟩ }
    let s2 : M.State := { s1 with receiverChoice := some false }
    let s3 : M.State := { s2 with delivered := true }
    have h1 : (M.handle (.inl (0, .sendPair ⟨false, false⟩ ⟨false, true⟩))).run s0 =
        pure (none, s1) := by
      erw [F.corruptRouter_handle_inl_run_pure 1 {1} (fun _ _ _ => rfl)]
      simp only [Fin.isValue, Finset.mem_singleton, zero_ne_one, ↓reduceIte,
        OTState.senderChallengeInput, OTMessages.select, s0, s1]
      rfl
    have h2 : (M.handle (.inr (.inl (1, .choose false)))).run s1 = pure (.inl none, s2) := by
      erw [F.corruptRouter_handle_inr_run_pure 1 {1} (fun _ _ _ => rfl) fot_onBackdoor_pure]
      simp only [routedPure, routeNet, Fin.isValue, Finset.mem_singleton, ↓reduceIte,
        OTState.senderChallengeInput, s1, s2]
      rfl
    have h3 : (M.handle (.inr (.inr .deliver))).run s2 = pure (.inr .ack, s3) := by
      erw [F.corruptRouter_handle_inr_run_pure 1 {1} (fun _ _ _ => rfl) fot_onBackdoor_pure]
      simp only [routedPure, routeNet, s2, s3]
      rfl
    have h4 : (M.handle (.inr (.inl (1, .query)))).run s3 =
        pure (.inl (some (.delivered false)), s3) := by
      erw [F.corruptRouter_handle_inr_run_pure 1 {1} (fun _ _ _ => rfl) fot_onBackdoor_pure]
      simp only [routedPure, routeNet, Fin.isValue, Finset.mem_singleton, ↓reduceIte,
        OTState.senderChallengeInput, OTState.receiverOutput, OTMessages.select, s3, s2, s1]
      rfl
    rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
    have hinit : M.init.eval = PMF.pure s0 := by
      simp [M, corruptRouter, IdealFunctionality.toProtocol, F, fotSenderChallenge, fot, s0]
    erw [hinit, PMF.pure_bind]
    dsimp only [senderPrivacyEnv]
    erw [closeEval_query_pure M h1, closeEval_query_pure M h2,
      closeEval_query_pure M h3, closeEval_query_pure M h4,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    simp
  cases b
  · exact heval0
  · rw [← exec_fotSenderChallenge_eq false (dummyAdversary 2 _ _) {(1 : Fin 2)}
      senderPrivacyEnv 1 [], heval0]

private theorem senderPrivacy_corruptReceiver_advantage_eq_zero :
    advantage (fotSenderChallenge Bool false false).toProtocol
      (fotSenderChallenge Bool false true).toProtocol
      (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) {(1 : Fin 2)} senderPrivacyEnv 1 [] = 0 :=
  le_antisymm
    (fotSenderChallenge_indistinguishableWithin false (dummyAdversary 2 _ _) {(1 : Fin 2)}
      Game.WithinQueries [] 1 4 senderPrivacyEnv (senderPrivacyEnv_isQueryBounded 1 []))
    zero_le

private theorem not_fotSenderLeaky_corruptReceiver_indistinguishable :
    ¬ Game.IndistinguishableWithin
        (fun Z κ => (exec (fotSenderLeakyChallenge Bool true false).toProtocol
          (dummyAdversary 2 _ _) {(1 : Fin 2)} Z κ []).eval)
        (fun Z κ => (exec (fotSenderLeakyChallenge Bool true true).toProtocol
          (dummyAdversary 2 _ _) {(1 : Fin 2)} Z κ []).eval)
        Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  Game.IndistinguishableWithin.not_of_lt 1 2 (otSenderLeakAttack true)
    (otSenderLeakAttack_isQueryBounded true 1 [])
    (lt_of_lt_of_eq (by norm_num)
      (advantage_otSenderLeakAttack_fotSenderLeaky true (by decide) 1 []).symm)

private def fotSenderUnrestrictedChoose (c₀ b : Bool) :
    IdealFunctionality 2 (OTSenderChallengeInput Bool) (OTOutput Bool) OTBackdoor OTBackdoorReply
    where
  State := OTState Bool
  init := (fot Bool).init
  onInput i x s :=
    if i = 1 then
      match x with
      | .choose c =>
        pure (none, if s.receiverChoice.isNone then { s with receiverChoice := some c } else s)
      | _ => (fotSenderChallenge Bool c₀ b).onInput i x s
    else (fotSenderChallenge Bool c₀ b).onInput i x s
  onBackdoor := (fot Bool).onBackdoor

private def unrestrictedChooseAttack :
    Environment 2 (OTSenderChallengeInput Bool) (OTOutput Bool)
      (RoutedNetQ 2 (OTSenderChallengeInput Bool) OTBackdoor)
      (RoutedNetR (OTOutput Bool) OTBackdoorReply) := fun _ _ => do
  let _ ← queryParty 0 (.sendPair ⟨false, false⟩ ⟨false, true⟩)
  let _ ← queryAdv (.inl (1, .choose true))
  let _ ← queryAdv (.inr .deliver)
  let r ← queryAdv (.inl (1, .query))
  return decide (r = .inl (some (.delivered false)))

private theorem eval_unrestrictedChooseAttack (b : Bool) :
    (exec (fotSenderUnrestrictedChoose false b).toProtocol (dummyAdversary 2 _ _) {(1 : Fin 2)}
      unrestrictedChooseAttack 1 []).eval = PMF.pure (!b) := by
  let M := corruptRouter {(1 : Fin 2)} ((fotSenderUnrestrictedChoose false b).toProtocol 1 {1})
  let s0 : M.State := ({} : OTState Bool)
  let s1 : M.State := { senderMsgs := some (if b then ⟨false, true⟩ else ⟨false, false⟩) }
  let s2 : M.State := { s1 with receiverChoice := some true }
  let s3 : M.State := { s2 with delivered := true }
  let F := fotSenderUnrestrictedChoose false b
  have hin : ∀ i x s, (F.onInput i x).run s = pure (if i = 1 then match x with
      | .choose c =>
        (none, if s.receiverChoice.isNone then { s with receiverChoice := some c } else s)
      | _ => OTState.senderChallengeInput false b i x s
    else OTState.senderChallengeInput false b i x s) := fun i x s => by
    dsimp only [F, fotSenderUnrestrictedChoose, fotSenderChallenge, fot, StateT.run]
    fin_cases i <;> cases x <;> simp [OTState.senderChallengeInput, apply_ite pure]
  have hbk : ∀ q s, (F.onBackdoor q).run s = pure (match q with
      | .query => (.status s.status, s)
      | .deliver => if s.senderMsgs.isSome && s.receiverChoice.isSome && !s.aborted then
          (.ack, { s with delivered := true }) else (.ack, s)
      | .abort => if !s.delivered then (.ack, { s with aborted := true }) else (.ack, s)) :=
    fun q s => by
      dsimp only [F, fotSenderUnrestrictedChoose, fot, StateT.run]
      cases q <;> simp [apply_ite pure]
  have h1 : (M.handle (.inl (0, .sendPair ⟨false, false⟩ ⟨false, true⟩))).run s0 =
      pure (none, s1) := by
    erw [F.corruptRouter_handle_inl_run_pure 1 {1} hin]
    simp only [Fin.isValue, Finset.mem_singleton, zero_ne_one, ↓reduceIte,
      OTState.senderChallengeInput, OTMessages.select, s0, s1]
    rfl
  have h2 : (M.handle (.inr (.inl (1, .choose true)))).run s1 = pure (.inl none, s2) := by
    erw [F.corruptRouter_handle_inr_run_pure 1 {1} hin hbk]
    dsimp only [routedPure, routeNet]
    simp only [Fin.isValue, Finset.mem_singleton, ↓reduceIte]
    rfl
  have h3 : (M.handle (.inr (.inr .deliver))).run s2 = pure (.inr .ack, s3) := by
    erw [F.corruptRouter_handle_inr_run_pure 1 {1} hin hbk]
    dsimp only [routedPure, routeNet]
    cases b <;> rfl
  have h4 : (M.handle (.inr (.inl (1, .query)))).run s3 =
      pure (.inl (some (.delivered b)), s3) := by
    erw [F.corruptRouter_handle_inr_run_pure 1 {1} hin hbk]
    dsimp only [routedPure, routeNet]
    simp only [Fin.isValue, Finset.mem_singleton, ↓reduceIte]
    cases b <;> rfl
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  have hinit : M.init.eval = PMF.pure s0 := by
    simp [M, corruptRouter, IdealFunctionality.toProtocol, fotSenderUnrestrictedChoose, fot, s0]
  erw [hinit, PMF.pure_bind]
  dsimp only [unrestrictedChooseAttack]
  erw [closeEval_query_pure M h1, closeEval_query_pure M h2,
    closeEval_query_pure M h3, closeEval_query_pure M h4,
    Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  cases b <;> simp

private theorem not_unrestrictedChoose_indistinguishable :
    ¬ Game.IndistinguishableWithin
        (fun Z κ => (exec (fotSenderUnrestrictedChoose false false).toProtocol
          (dummyAdversary 2 _ _) {(1 : Fin 2)} Z κ []).eval)
        (fun Z κ => (exec (fotSenderUnrestrictedChoose false true).toProtocol
          (dummyAdversary 2 _ _) {(1 : Fin 2)} Z κ []).eval)
        Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hqb : (unrestrictedChooseAttack 1 []).IsQueryBounded 4 :=
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
          (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0
  have hadv :
      advantage (fotSenderUnrestrictedChoose false false).toProtocol
        (fotSenderUnrestrictedChoose false true).toProtocol
        (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) {(1 : Fin 2)} unrestrictedChooseAttack 1 [] =
        1 := by
    rw [advantage, eval_unrestrictedChooseAttack false, eval_unrestrictedChooseAttack true]
    simp [Game.advantage, Game.succProbability]
  exact Game.IndistinguishableWithin.not_of_lt 1 4 unrestrictedChooseAttack hqb
    (lt_of_lt_of_eq (by norm_num) hadv.symm)

/-! ### Receiver privacy (`C = {0}`) and leaky choice-bit break -/

private theorem receiverChallengeInput_mask_poll :
    OTState.receiverChallengeInput (M := Bool) true 1 .query
        { senderMsgs := some ⟨false, true⟩, receiverChoice := some true, delivered := true } =
      (some (.delivered PUnit.unit),
        { senderMsgs := some ⟨false, true⟩, receiverChoice := some true, delivered := true }) :=
  rfl

private def receiverPrivacyEnv :
    Environment 2 (OTReceiverChallengeInput Bool) (OTOutput PUnit)
      (RoutedNetQ 2 (OTReceiverChallengeInput Bool) OTBackdoor)
      (RoutedNetR (OTOutput PUnit) OTBackdoorReply) := fun _ _ => do
  let _ ← queryAdv (.inl (0, .send ⟨false, true⟩))
  let _ ← queryParty 1 (.choosePair false true)
  let _ ← queryAdv (.inr .deliver)
  let r ← queryParty 1 .query
  return decide (r = some (.delivered PUnit.unit))

private theorem receiverPrivacyEnv_isQueryBounded (κ : ℕ) (z : List Bool) :
    (receiverPrivacyEnv κ z).IsQueryBounded 4 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

private theorem receiverPrivacy_corruptSender_eval (b : Bool) :
    (exec (fotReceiverChallenge Bool b).toProtocol (dummyAdversary 2 _ _) {(0 : Fin 2)}
      receiverPrivacyEnv 1 []).eval = PMF.pure true := by
  have heval0 :
      (exec (fotReceiverChallenge Bool false).toProtocol (dummyAdversary 2 _ _)
        {(0 : Fin 2)} receiverPrivacyEnv 1 []).eval = PMF.pure true := by
    let F := fotReceiverChallenge Bool false
    let M := corruptRouter {(0 : Fin 2)} (F.toProtocol 1 {(0 : Fin 2)})
    let s0 : M.State := ({} : OTState Bool)
    let s1 : M.State := { senderMsgs := some ⟨false, true⟩ }
    let s2 : M.State := { s1 with receiverChoice := some false }
    let s3 : M.State := { s2 with delivered := true }
    have h1 : (M.handle (.inr (.inl (0, .send ⟨false, true⟩)))).run s0 =
        pure (.inl none, s1) := by
      erw [F.corruptRouter_handle_inr_run_pure 1 {0} (fun _ _ _ => rfl) fot_onBackdoor_pure]
      simp only [routedPure, routeNet, Fin.isValue, Finset.mem_singleton, ↓reduceIte,
        OTState.receiverChallengeInput, s0, s1]
      rfl
    have h2 : (M.handle (.inl (1, .choosePair false true))).run s1 = pure (none, s2) := by
      erw [F.corruptRouter_handle_inl_run_pure 1 {0} (fun _ _ _ => rfl)]
      simp only [Fin.isValue, Finset.mem_singleton, one_ne_zero, ↓reduceIte,
        OTState.receiverChallengeInput, s1, s2]
      rfl
    have h3 : (M.handle (.inr (.inr .deliver))).run s2 = pure (.inr .ack, s3) := by
      erw [F.corruptRouter_handle_inr_run_pure 1 {0} (fun _ _ _ => rfl) fot_onBackdoor_pure]
      simp only [routedPure, routeNet, s2, s3]
      rfl
    have h4 : (M.handle (.inl (1, .query))).run s3 =
        pure (some (.delivered PUnit.unit), s3) := by
      erw [F.corruptRouter_handle_inl_run_pure 1 {0} (fun _ _ _ => rfl)]
      simp only [Fin.isValue, Finset.mem_singleton, one_ne_zero, ↓reduceIte,
        OTState.receiverChallengeInput, OTState.receiverOutput, s3, s2, s1]
      rfl
    rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
    have hinit : M.init.eval = PMF.pure s0 := by
      simp [M, corruptRouter, IdealFunctionality.toProtocol, F, fotReceiverChallenge, fot, s0]
    erw [hinit, PMF.pure_bind]
    dsimp only [receiverPrivacyEnv]
    erw [closeEval_query_pure M h1, closeEval_query_pure M h2,
      closeEval_query_pure M h3, closeEval_query_pure M h4,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    simp
  cases b
  · exact heval0
  · rw [← exec_fotReceiverChallenge_eq (dummyAdversary 2 _ _) {(0 : Fin 2)}
      receiverPrivacyEnv 1 [], heval0]

private theorem receiverPrivacy_corruptSender_advantage_eq_zero :
    advantage (fotReceiverChallenge Bool false).toProtocol
      (fotReceiverChallenge Bool true).toProtocol
      (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) {(0 : Fin 2)} receiverPrivacyEnv 1 [] = 0 :=
  le_antisymm
    (fotReceiverChallenge_indistinguishableWithin (dummyAdversary 2 _ _) {(0 : Fin 2)}
      Game.WithinQueries [] 1 4 receiverPrivacyEnv (receiverPrivacyEnv_isQueryBounded 1 []))
    zero_le

private theorem not_fotReceiverLeaky_corruptSender_indistinguishable :
    ¬ Game.IndistinguishableWithin
        (fun Z κ => (exec (fotReceiverLeakyChallenge Bool false).toProtocol
          (dummyAdversary 2 _ _) {(0 : Fin 2)} Z κ []).eval)
        (fun Z κ => (exec (fotReceiverLeakyChallenge Bool true).toProtocol
          (dummyAdversary 2 _ _) {(0 : Fin 2)} Z κ []).eval)
        Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  Game.IndistinguishableWithin.not_of_lt 1 2 (otChoiceLeakAttack Bool)
    (otChoiceLeakAttack_isQueryBounded Bool 1 [])
    (lt_of_lt_of_eq (by norm_num)
      (advantage_otChoiceLeakAttack_fotReceiverLeaky Bool (by decide) 1 []).symm)

/-! ### State invariants (`execMachine`), `fot_deliverySound_succWithin`, and boundaries -/

private theorem valid_and_monotone_corruptReceiver_send :
    let A := dummyAdversary 2 (RoutedNetQ 2 (OTInput Bool) OTBackdoor)
      (RoutedNetR (OTOutput Bool) OTBackdoorReply)
    let st₀ : (execMachine (fot Bool).toProtocol A 1 {(1 : Fin 2)}).State :=
      (PUnit.unit, ({} : OTState Bool))
    ∀ a st₁, (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fot Bool).toProtocol A 1 {(1 : Fin 2)}).runFrom
        (queryParty 0 (.send ⟨false, true⟩)) st₀)).support →
      OTValidState st₁.2 ∧ OTState.Monotone st₀.2 st₁.2 := by
  intro A st₀ a st₁ hrun
  have hinit : st₀ ∈ (execMachine (fot Bool).toProtocol A 1 {(1 : Fin 2)}).init.eval.support := by
    erw [ProbComp.eval_bind, PMF.mem_support_bind_iff]
    refine ⟨{}, by erw [ProbComp.eval_pure, PMF.mem_support_pure_iff], ?_⟩
    erw [ProbComp.eval_bind, PMF.mem_support_bind_iff]
    exact ⟨PUnit.unit, by erw [ProbComp.eval_pure, PMF.mem_support_pure_iff],
      by erw [ProbComp.eval_pure, PMF.mem_support_pure_iff]⟩
  exact ⟨execMachine_fot_validState A 1 {(1 : Fin 2)} _ hinit hrun,
    execMachine_fot_monotone A 1 {(1 : Fin 2)} _ st₀ hrun⟩

private def corruptReceiverDeliveryAdv :
    OTDeliveryAdv Bool (RoutedNetQ 2 (OTInput Bool) OTBackdoor)
      (RoutedNetR (OTOutput Bool) OTBackdoorReply) where
  chooseMsgs _ _ := pure ⟨false, true⟩
  chooseBit _ _ := pure false
  deliverPhase _ _ := do
    let _ ← queryNet (.inl (1, .choose true))
    let _ ← queryNet (.inr .deliver)
    pure ()

private theorem corruptReceiver_deliverySound_eq_zero :
    (otDeliveryGame (fot Bool).toProtocol (dummyAdversary 2 _ _) {(1 : Fin 2)} []
      corruptReceiverDeliveryAdv 1).succProbability = 0 :=
  le_antisymm
    (fot_deliverySound_succWithin (dummyAdversary 2 _ _) (by decide) []
      (fun _ (_ : ULift.{1} ℕ) _ => True) 1 ⟨1⟩ corruptReceiverDeliveryAdv trivial)
    zero_le

private def corruptSenderDeliveryAdv :
    OTDeliveryAdv Bool (RoutedNetQ 2 (OTInput Bool) OTBackdoor)
      (RoutedNetR (OTOutput Bool) OTBackdoorReply) where
  chooseMsgs _ _ := pure ⟨false, true⟩
  chooseBit _ _ := pure false
  deliverPhase _ _ := do
    let _ ← queryNet (.inl (0, .send ⟨true, false⟩))
    let _ ← queryNet (.inr .deliver)
    pure ()

private def fotWrongBranch :
    IdealFunctionality 2 (OTInput Bool) (OTOutput Bool) OTBackdoor OTBackdoorReply where
  State := OTState Bool
  init := (fot Bool).init
  onInput i x s :=
    if i = 1 then
      match x with
      | .query =>
        pure (if s.delivered then
            match s.senderMsgs, s.receiverChoice with
            | some msgs, some b => some (.delivered (msgs.select (!b)))
            | _, _ => none
          else none, s)
      | _ => (fot Bool).onInput i x s
    else (fot Bool).onInput i x s
  onBackdoor := (fot Bool).onBackdoor

private theorem eval_corruptSenderDeliveryAdv :
    otDeliveryGame (fot Bool).toProtocol (dummyAdversary 2 _ _) {(0 : Fin 2)} []
      corruptSenderDeliveryAdv 1 = PMF.pure true := by
  let M := corruptRouter {(0 : Fin 2)} ((fot Bool).toProtocol 1 {(0 : Fin 2)})
  let s0 : M.State := ({} : OTState Bool)
  let s1 : M.State := { receiverChoice := some false }
  let s2 : M.State := { s1 with senderMsgs := some ⟨true, false⟩ }
  let s3 : M.State := { s2 with delivered := true }
  have hin : ∀ i x s, ((fot Bool).onInput i x).run s = pure (if i = 0 then match x with
      | .send msgs => if s.senderMsgs.isNone then (none, { s with senderMsgs := some msgs })
        else (none, s)
      | _ => (none, s)
    else match x with
      | .choose b =>
        if s.receiverChoice.isNone then (none, { s with receiverChoice := some b }) else (none, s)
      | .query => (s.receiverOutput, s)
      | _ => (none, s)) := fun i x s => by
    dsimp only [fot, StateT.run]
    by_cases hi : i = 0 <;> cases x <;> simp [hi, apply_ite pure]
  have hbk : ∀ q s, ((fot Bool).onBackdoor q).run s = pure (match q with
      | .query => (.status s.status, s)
      | .deliver => if s.senderMsgs.isSome && s.receiverChoice.isSome && !s.aborted then
          (.ack, { s with delivered := true }) else (.ack, s)
      | .abort => if !s.delivered then (.ack, { s with aborted := true }) else (.ack, s)) :=
    fun q s => by dsimp only [fot, StateT.run]; cases q <;> simp [apply_ite pure]
  rw [otDeliveryGame]
  simp only [execMachine, dummyAdversary, Machine.run_comp, Machine.liftRight_id, Machine.link_id]
  rw [Machine.eval_run_eq_bind_closeEval]
  have hinit : M.init.eval = PMF.pure s0 := by
    simp [M, corruptRouter, IdealFunctionality.toProtocol, fot, s0]
  rw [hinit, PMF.pure_bind]
  dsimp only [otDeliveryProgram, corruptSenderDeliveryAdv, queryParty, liftNet,
    Machine.liftRightProgram]
  simp only [OracleComp.interpret_pure, pure_bind]
  erw [closeEval_query_pure M
    ((fot Bool).corruptRouter_handle_inl_run_pure 1 {0} hin 0 (.send ⟨false, true⟩) s0)]
  erw [closeEval_query_pure M
    ((fot Bool).corruptRouter_handle_inl_run_pure 1 {0} hin 1 (.choose false) s0)]
  rw [OracleComp.interpret_bind]
  erw [OracleComp.interpret_query]; dsimp only [OracleComp.sumHandler]; rw [bind_assoc]
  erw [closeEval_query_pure M
    ((fot Bool).corruptRouter_handle_inr_run_pure 1 {0} hin hbk (.inl (0, .send ⟨true, false⟩)) s1)]
  rw [OracleComp.interpret_bind]
  erw [OracleComp.interpret_query]; dsimp only [OracleComp.sumHandler]; rw [bind_assoc]
  erw [closeEval_query_pure M
    ((fot Bool).corruptRouter_handle_inr_run_pure 1 {0} hin hbk (.inr .deliver) s2)]
  rw [OracleComp.interpret_pure, pure_bind]
  erw [closeEval_query_pure M
    ((fot Bool).corruptRouter_handle_inl_run_pure 1 {0} hin 1 .query s3)]
  simp only [Fin.isValue, Finset.mem_singleton, one_ne_zero, ↓reduceIte,
    OTState.receiverOutput, OTMessages.select, s3, s2, s1, Bool.false_eq_true]
  erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  rfl

private theorem not_corruptSender_deliverySound_succWithin :
    ¬ Game.SuccWithin (otDeliveryGame (fot Bool).toProtocol (dummyAdversary 2 _ _) {(0 : Fin 2)} [])
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hprob :
      (otDeliveryGame (fot Bool).toProtocol (dummyAdversary 2 _ _) {(0 : Fin 2)} []
        corruptSenderDeliveryAdv 1).succProbability = 1 := by
    rw [eval_corruptSenderDeliveryAdv]
    simp [Game.succProbability]
  exact Game.SuccWithin.not_of_lt 1 () corruptSenderDeliveryAdv trivial
    (lt_of_lt_of_eq (by norm_num) hprob.symm)

private def honestDeliverAdv :
    OTDeliveryAdv Bool (RoutedNetQ 2 (OTInput Bool) OTBackdoor)
      (RoutedNetR (OTOutput Bool) OTBackdoorReply) where
  chooseMsgs _ _ := pure ⟨false, true⟩
  chooseBit _ _ := pure false
  deliverPhase _ _ := do
    let _ ← queryNet (.inr .deliver)
    pure ()

private theorem honest_deliverySound_eq_zero :
    (otDeliveryGame (fot Bool).toProtocol (dummyAdversary 2 _ _) ∅ []
      honestDeliverAdv 1).succProbability = 0 :=
  le_antisymm (fot_deliverySound_succWithin (dummyAdversary 2 _ _) (Finset.notMem_empty 0) []
    (fun _ (_ : Unit) _ => True) 1 () honestDeliverAdv trivial) zero_le

private theorem not_fotWrongBranch_deliverySound_succWithin :
    ¬ Game.SuccWithin (otDeliveryGame fotWrongBranch.toProtocol (dummyAdversary 2 _ _) ∅ [])
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  let M := corruptRouter ∅ (fotWrongBranch.toProtocol 1 ∅)
  let s0 : M.State := ({} : OTState Bool)
  let s1 : M.State := { senderMsgs := some ⟨false, true⟩ }
  let s2 : M.State := { s1 with receiverChoice := some false }
  let s3 : M.State := { s2 with delivered := true }
  have hin : ∀ i x s, (fotWrongBranch.onInput i x).run s = pure (if i = 1 then match x with
      | .choose b =>
        if s.receiverChoice.isNone then (none, { s with receiverChoice := some b }) else (none, s)
      | .query => (if s.delivered then
          match s.senderMsgs, s.receiverChoice with
          | some msgs, some b => some (.delivered (msgs.select (!b))) | _, _ => none else none, s)
      | _ => (none, s)
    else if i = 0 then match x with
      | .send msgs =>
        if s.senderMsgs.isNone then (none, { s with senderMsgs := some msgs }) else (none, s)
      | _ => (none, s) else (none, s)) := fun i x s => by
    dsimp only [fotWrongBranch, fot, StateT.run]
    fin_cases i <;> cases x <;> simp [apply_ite pure]
  have hbk : ∀ q s, (fotWrongBranch.onBackdoor q).run s = pure (match q with
      | .query => (.status s.status, s)
      | .deliver => if s.senderMsgs.isSome && s.receiverChoice.isSome && !s.aborted then
          (.ack, { s with delivered := true }) else (.ack, s)
      | .abort => if !s.delivered then (.ack, { s with aborted := true }) else (.ack, s)) :=
    fun q s => by dsimp only [fotWrongBranch, fot, StateT.run]; cases q <;> simp [apply_ite pure]
  have heval : otDeliveryGame fotWrongBranch.toProtocol (dummyAdversary 2 _ _) ∅ []
      honestDeliverAdv 1 = PMF.pure true := by
    rw [otDeliveryGame]
    simp only [execMachine, dummyAdversary, Machine.run_comp, Machine.liftRight_id, Machine.link_id]
    rw [Machine.eval_run_eq_bind_closeEval]
    have hinit : M.init.eval = PMF.pure s0 := by
      simp [M, corruptRouter, IdealFunctionality.toProtocol, fotWrongBranch, fot, s0]
    rw [hinit, PMF.pure_bind]
    dsimp only [otDeliveryProgram, honestDeliverAdv, queryParty, liftNet, Machine.liftRightProgram]
    simp only [OracleComp.interpret_pure, pure_bind]
    erw [closeEval_query_pure M
      (fotWrongBranch.corruptRouter_handle_inl_run_pure 1 ∅ hin 0 (.send ⟨false, true⟩) s0)]
    erw [closeEval_query_pure M
      (fotWrongBranch.corruptRouter_handle_inl_run_pure 1 ∅ hin 1 (.choose false) s1)]
    rw [OracleComp.interpret_bind]
    erw [OracleComp.interpret_query]; dsimp only [OracleComp.sumHandler]; rw [bind_assoc]
    erw [closeEval_query_pure M
      (fotWrongBranch.corruptRouter_handle_inr_run_pure 1 ∅ hin hbk (.inr .deliver) s2)]
    rw [OracleComp.interpret_pure, pure_bind]
    erw [closeEval_query_pure M
      (fotWrongBranch.corruptRouter_handle_inl_run_pure 1 ∅ hin 1 .query s3)]
    simp only [Fin.isValue, Finset.notMem_empty, ↓reduceIte, OTMessages.select, s3, s2, s1,
      Bool.false_eq_true, Bool.not_false]
    erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    rfl
  have hprob :
      (otDeliveryGame fotWrongBranch.toProtocol (dummyAdversary 2 _ _) ∅ []
        honestDeliverAdv 1).succProbability = 1 := by
    rw [heval]; simp [Game.succProbability]
  exact Game.SuccWithin.not_of_lt 1 () honestDeliverAdv trivial
    (lt_of_lt_of_eq (by norm_num) hprob.symm)

end Cslib.Crypto.Protocols.UC.Tests.ConcreteUcObliviousTransfer
