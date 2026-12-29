/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Functionality.StringOTConcrete

/-!
# External tests for concrete string oblivious transfer security

Exercises `CslibFrontier/Crypto/Protocols/UC/Functionality/StringOTConcrete.lean` at closed string
lengths: call budgets, both privacy theorems together with the errors they rule out, delivery on
accepted and rejected pairs, and the explicit four-call witnesses.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCStringOTConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal

/-! ### Call budgets -/

-- The honest run draws no randomness, and a one-call adversary with a three-call environment costs
-- at most seven calls.
private theorem budgets (msgs : OTMessages (List Bool)) (b : Bool)
    {A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool)) OTBackdoor OTBackdoorReply
      Unit Unit}
    {Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) Unit Unit}
    (hA : (A 5 {1}).IsBounded 1) (hZ : OracleComp.IsQueryBounded (Z 5 []) 3) :
    (runStringOT (fun _ => 2) ∅ 5 (stringOTHonestProgram msgs b)).IsQueryBounded 0 ∧
      (exec (fotFixedLen fun _ => 2).toProtocol A {1} Z 5 []).IsQueryBounded 7 := by
  refine ⟨runStringOT_isQueryBounded _ _ ?_, exec_fotFixedLen_isQueryBounded _ hA hZ⟩
  exact (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.query _

/-! ### Delivery -/

-- Both choices deliver their own string, and a pair with one off-length string delivers nothing.
private theorem honest_delivery :
    runStringOT (fun _ => 2) ∅ 0 (stringOTHonestProgram ⟨[true, false], [false, true]⟩ false) =
        pure (some (.delivered [true, false])) ∧
      runStringOT (fun _ => 2) ∅ 0 (stringOTHonestProgram ⟨[true, false], [false, true]⟩ true) =
        pure (some (.delivered [false, true])) ∧
      runStringOT (fun _ => 2) ∅ 0 (stringOTHonestProgram ⟨[true, false], [false]⟩ false) =
        pure none := by
  simp [runStringOT_honest, OTMessages.select]

-- Delivery soundness with a corrupted receiver and with no corruption, for every call budget.
private theorem delivery_sound (adv : OTDeliveryAdv (List Bool)
      (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
      (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply)) :
    Game.succProbability (otDeliveryGame (fotFixedLen fun κ => κ).toProtocol
        (dummyAdversary 2 _ _) ∅ [] adv 7) = 0 ∧
      Game.succProbability (otDeliveryGame (fotFixedLen fun κ => κ).toProtocol
        (dummyAdversary 2 _ _) {1} [] adv 7) = 0 :=
  ⟨nonpos_iff_eq_zero.mp (fotFixedLen_deliverySound_succWithin (Resource := Unit) _ _ (by decide)
      (fun _ _ _ => True) [] 7 () adv trivial),
    nonpos_iff_eq_zero.mp (fotFixedLen_deliverySound_succWithin (Resource := Unit) _ _ (by decide)
      (fun _ _ _ => True) [] 7 () adv trivial)⟩

/-! ### Unselected-message secrecy -/

/-- Read the corrupted receiver's port and return the delivered string, or `[]`. -/
private def readPort : StringOTProg (List Bool) := do
  let r ← queryAdv (.inl (1, .query))
  pure <| match r with
    | .inl (some (.delivered m)) => m
    | _ => []

private theorem pair_slots :
    otPairAt false [true] [false] = ⟨[true], [false]⟩ ∧
      otPairAt true [true] [false] = ⟨[false], [true]⟩ ∧
      (otPairAt true [true] [false]).select true = [true] ∧
      (otPairAt true [true] [false]).select (!true) = [false] :=
  ⟨rfl, rfl, otPairAt_select _ _ _, otPairAt_select_not _ _ _⟩

-- The challenge swaps equal-length strings only.
private theorem challenge_values :
    stringOTChallenge false ([true], [false], []) = [true] ∧
      stringOTChallenge true ([true], [false], []) = [false] ∧
      stringOTChallenge true ([true], [], []) = [true] := by
  decide

/-- Corrupted receiver that, after the sender's submission, tries to switch its choice to the other
slot and then reads. -/
private def switchAdv : StringOTSenderAdv Unit (List Bool) where
  choice _ := false
  offer _ := pure ([true, true], ())
  finish _ _ := do
    let _ ← queryAdv (.inl (1, .choose true))
    let _ ← queryAdv (.inr .deliver)
    readPort

-- Switching the choice does not help: the run is the same for two challenges of equal length.
private theorem switch_secrecy (κ : ℕ) :
    runStringOT (fun _ => 2) {1} κ
        (stringOTSenderProgram true switchAdv (fun _ => [false, false]) κ) =
      runStringOT (fun _ => 2) {1} κ
        (stringOTSenderProgram true switchAdv (fun _ => [false, true]) κ) :=
  runStringOT_unselected_eq _ (by simp) _ (fun _ => rfl) κ

-- The equal-length convention is needed: an off-length unselected string is rejected, and the
-- backdoor status reveals it.
private theorem off_length_status :
    let s : FixedLenOTState := { msgLen := 1, ot := { receiverChoice := some false } }
    (fotFixedLenBackdoor .query (fotFixedLenInput 0 (.send (otPairAt false [true] [true])) s).2).1 =
        .status ⟨true, true, false, false⟩ ∧
      (fotFixedLenBackdoor .query (fotFixedLenInput 0 (.send (otPairAt false [true] [])) s).2).1 =
        .status ⟨false, true, false, false⟩ :=
  ⟨rfl, rfl⟩

-- The same distinguisher has advantage `0` on the unselected slot and `1` on the selected slot, so
-- error `1 / 2` at four calls holds for the former and fails for the latter.
private theorem unselected_versus_selected :
    Game.advantage (stringOTSenderGame (fun _ => 3) {1} true false
          (stringOTReadDistinguisher fun _ => 3) 0)
        (stringOTSenderGame (fun _ => 3) {1} true true
          (stringOTReadDistinguisher fun _ => 3) 0) = 0 ∧
      Game.advantage (stringOTSenderGame (fun _ => 3) {1} false false
          (stringOTReadDistinguisher fun _ => 3) 0)
        (stringOTSenderGame (fun _ => 3) {1} false true
          (stringOTReadDistinguisher fun _ => 3) 0) = 1 ∧
      ¬ Game.IndistinguishableWithin (stringOTSenderGame (fun _ => 3) {1} false false)
        (stringOTSenderGame (fun _ => 3) {1} false true) StringOTSenderAdv.WithinCalls
        (fun _ _ => 1 / 2) :=
  ⟨nonpos_iff_eq_zero.mp (fotFixedLen_unselected_indistinguishableWithin _ (by simp)
      StringOTSenderAdv.WithinCalls 0 4 _ (stringOTReadAdv_withinCalls _ _ _ 0)),
    advantage_stringOTReadDistinguisher_selected (by decide),
    not_fotFixedLen_selected_indistinguishableWithin (κ := 0) (by decide) (by norm_num)⟩

-- For three-bit strings the guessing bound is `1 / 8`; the reader attains it on the unselected slot
-- and guesses the selected string with certainty.
private theorem guessing_three_bits (adv : StringOTSenderAdv Unit (List Bool)) :
    Game.succProbability (stringOTGuessGame (fun _ => 3) {1} true adv 0) ≤ 1 / 8 ∧
      Game.succProbability (stringOTGuessGame (fun _ => 3) {1} true
        (stringOTReadAdv (fun _ => 3) (fun _ => ()) fun _ m => m) 0) = 1 / 8 ∧
      Game.succProbability (stringOTGuessGame (fun _ => 3) {1} false
        (stringOTReadAdv (fun _ => 3) (fun _ => ()) fun _ m => m) 0) = 1 := by
  have h8 : ((2 : ℝ≥0) ^ 3)⁻¹ = 1 / 8 := by norm_num
  refine ⟨?_, ?_, succProbability_stringOTReadAdv_selected _ 0⟩
  · exact (fotFixedLen_unselected_guess_succWithin (Resource := Unit) _ (by simp)
      (fun _ _ _ => True) 0 () adv trivial).trans_eq h8
  · exact (succProbability_stringOTReadAdv_unselected _ 0).trans h8

-- The reader returns its own zero string when the challenge is hidden, and the challenge otherwise.
private theorem reader_output :
    runStringOT (fun _ => 2) {1} 0 (stringOTSenderProgram true
        (stringOTReadAdv (fun _ => 2) (fun _ => ()) fun _ m => m) (fun _ => [true, false]) 0) =
        pure [false, false] ∧
      runStringOT (fun _ => 2) {1} 0 (stringOTSenderProgram false
        (stringOTReadAdv (fun _ => 2) (fun _ => ()) fun _ m => m) (fun _ => [true, false]) 0) =
        pure [true, false] :=
  ⟨runStringOT_stringOTReadAdv _ _ true rfl, runStringOT_stringOTReadAdv _ _ false rfl⟩

/-! ### Choice privacy -/

/-- Corrupted sender that submits a pair, releases the output, and reads the backdoor status. -/
private def statusAdv : StringOTReceiverAdv where
  offer _ := pure (false, true, [])
  finish _ _ := do
    let _ ← queryAdv (.inl (0, .send ⟨[false], [true]⟩))
    let _ ← queryAdv (.inr .deliver)
    let r ← queryAdv (.inr .query)
    pure (decide (r = .inr (.status ⟨true, true, true, false⟩)))

private theorem statusAdv_noPoll (κ : ℕ) : statusAdv.NoPoll κ := fun _ =>
  (OracleComp.QueriesSatisfy.query trivial).bind fun _ =>
    (OracleComp.QueriesSatisfy.query trivial).bind fun _ =>
      (OracleComp.QueriesSatisfy.query trivial).bind fun _ => .pure _

private theorem noPoll_query_cases :
    ¬ StringOTNoPollQuery (.inl (1, .query)) ∧ StringOTNoPollQuery (.inl (0, .query)) ∧
      StringOTNoPollQuery (.inl (1, .choose true)) ∧
      StringOTNoPollQuery (.inr (.inl (1, .query))) :=
  ⟨fun h => h rfl, by simp [StringOTNoPollQuery], trivial, trivial⟩

-- A corrupted sender reading the status learns nothing, while the polling witness has advantage
-- `1`; hence error `1 / 2` at four calls fails without the no-poll condition.
private theorem choice_status_versus_poll :
    runStringOT (fun _ => 1) {0} 0 (stringOTReceiverProgram false statusAdv 0) =
        runStringOT (fun _ => 1) {0} 0 (stringOTReceiverProgram true statusAdv 0) ∧
      Game.advantage (stringOTReceiverGame (fun _ => 1) {0} false statusAdv 0)
        (stringOTReceiverGame (fun _ => 1) {0} true statusAdv 0) = 0 ∧
      Game.advantage (stringOTReceiverGame (fun _ => 1) {0} false (stringOTPollAdv fun _ => 1) 0)
        (stringOTReceiverGame (fun _ => 1) {0} true (stringOTPollAdv fun _ => 1) 0) = 1 ∧
      ¬ Game.IndistinguishableWithin (stringOTReceiverGame (fun _ => 1) {0} false)
        (stringOTReceiverGame (fun _ => 1) {0} true) StringOTReceiverAdv.WithinCalls
        (fun _ _ => 1 / 2) :=
  ⟨runStringOT_choice_eq _ _ (statusAdv_noPoll 0),
    nonpos_iff_eq_zero.mp (fotFixedLen_choice_indistinguishableWithin (Resource := Unit) _ _
      (fun _ _ _ => True) 0 () statusAdv ⟨trivial, statusAdv_noPoll 0⟩),
    advantage_stringOTPollAdv (by decide),
    not_fotFixedLen_choice_indistinguishableWithin_of_poll (κ := 0) (by decide)
      (by norm_num)⟩

-- The polling witness violates the no-poll condition whenever strings are nonempty, although it
-- stays within four calls.
private theorem pollAdv_not_noPoll :
    (stringOTPollAdv fun _ => 1).WithinCalls 0 4 ∧ ¬ (stringOTPollAdv fun _ => 1).NoPoll 0 := by
  refine ⟨stringOTPollAdv_withinCalls _ 0, fun h => ?_⟩
  have hzero := (fotFixedLen_choice_indistinguishableWithin (Resource := Unit) (fun _ => 1) {0}
    (fun _ _ _ => True)) 0 () (stringOTPollAdv fun _ => 1) ⟨trivial, h⟩
  rw [advantage_stringOTPollAdv (by decide)] at hzero
  exact absurd hzero (by norm_num)

end CslibFrontierTests.Crypto.UCStringOTConcrete
