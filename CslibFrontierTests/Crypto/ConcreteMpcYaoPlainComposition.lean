/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainComposition.Concrete

/-!
# Concrete tests for Plain-model Yao composition transfers and leakage witnesses

Exercises the conditional concrete composition transfers
(`composedProtocol_garbler_indistinguishableWithin_of_transfer` with `faithfulOneBitOTProtocol` at
`ε = 0` for `n > 0` and `composedProtocol_evaluator_indistinguishableWithin_of_transfer` over
`prvSimGame`, lifted via `Game.IndistinguishableWithin.indistinguishable`) together with
`private` toy `AND` real-vs-real execution advantage `= 1` leakage refutations (`leakyAndGarbling`,
`transparentChoiceOTProtocol`, `faithfulOneBitOTProtocol`).
-/

set_option linter.privateModule false

namespace Cslib.Crypto.Protocols.ConcreteMpcYaoPlainCompositionTests

open Cslib.Crypto
open Cslib.Crypto.Garbling
open Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.Yao
open Cslib.Probability
open scoped NNReal

/-- 2-input `AND` projective garbling scheme encoding wire bits identically as `[b]` (leaks input
tokens while satisfying `G.Correct` and `G.encode = projectiveEncode`). -/
private def leakyAndGarbling : Garbling.Scheme Unit where
  inLen _ := 2
  outLen _ := 1
  size _ := 1
  ev _ x := [x.getD 0 false && x.getD 1 false]
  coinLen _ _ _ _ := 0
  gb _ _ _ := ⟨[], [false, true, false, true], []⟩
  encode := projectiveEncode
  evalGarbled _ X := X
  decode _ Y := some [Y.getD 0 false && Y.getD 1 false]

private theorem leakyAndGarbling_correct : leakyAndGarbling.Correct := by
  intro k _ _ x hx g hg
  rw [Scheme.mem_support_eval_garble_iff] at hg
  rcases hg with ⟨coins, hlen, rfl⟩
  have hx2 : x.length = 2 := hx
  rcases x with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hx2
  cases a <;> cases b <;>
    exact by
      simp only [leakyAndGarbling]
      decide

/-- Two-round plain-model `noOracleSpec` OT schedule sending the receiver's choice bit `q 1 0` in
the clear to the sender (`transparentChoiceOTProtocol`). -/
private def transparentOTSchedule : Schedule 2 noOracleSpec :=
  [.message 1 0 (Fin 1 → Bool), .message 0 1 (Fin 1 → List Bool)]

/-- Plain-model transparent OT protocol leaking receiver choice bits to party `0`. -/
private noncomputable def transparentChoiceOTProtocol :
    Protocol 2 noOracleSpec transparentOTSchedule
      ((batchOTSpec 1 (List Bool)).Query ()) (fun _ => Unit)
      ((batchOTSpec 1 (List Bool)).Answer ()) where
  sampleCoins _ := pure ()
  steps := .message (fun (choice, _) => choice)
    (.message (fun ((offer, _), recv) j => offer j (recv rfl j))
      (.done fun (i : Fin 2) => match i with | 0 => fun _ => () | 1 => fun (_, recv) => recv rfl))

/-- Plain-model faithful OT schedule (sender sends offer table to receiver). -/
private def faithfulOTSchedule : Schedule 2 noOracleSpec :=
  [.message 0 1 (Fin 1 → Bool → List Bool)]

/-- Plain-model faithful OT protocol where sender sends the offer pair `q 0` to receiver
and receiver selects locally (`faithfulOneBitOTProtocol`), hiding `q 1` from party `0`. -/
private noncomputable def faithfulOneBitOTProtocol :
    Protocol 2 noOracleSpec faithfulOTSchedule
      ((batchOTSpec 1 (List Bool)).Query ()) (fun _ => Unit)
      ((batchOTSpec 1 (List Bool)).Answer ()) where
  sampleCoins _ := pure ()
  steps := .message (fun (offer, _) => offer)
    (.done fun i => match i with
      | 0 => fun _ => ()
      | 1 => fun ((choice, _), recv) j => recv rfl j (choice j))

private abbrev andParams : Params leakyAndGarbling :=
  ⟨(), 1, by decide⟩

private def andInput (x₀ x₁ : Bool) : (i : Fin 2) → Input andParams i :=
  Fin.cases (fun _ => x₀) (fun _ _ => x₁)

private def otLeakChoiceDistinguisher :
    ∀ (_n : ℕ), ((i : ({0} : Finset (Fin 2))) →
      PartyView (Input andParams) (Schedule.ComposedCoins (fun _ => fun _ => Unit) Coins
        (schedule andParams)) (Schedule.compose (fun _ => transparentOTSchedule)
        (schedule andParams)) i) × ((i : Fin 2) → List Bool) → ProbComp Bool :=
  fun _ ⟨v, _⟩ =>
    let view0 : PartyView (Input andParams)
        (Schedule.ComposedCoins (fun _ => fun _ => Unit) Coins (schedule andParams))
        (Schedule.compose (fun _ => transparentOTSchedule) (schedule andParams)) 0 :=
      v ⟨0, by decide⟩
    let ⟨_, otChoice, _⟩ := view0.received
    pure (otChoice rfl 0)

private theorem protocol_leakyAnd_sampleCoins (n : ℕ) :
    (protocol leakyAndGarbling n andParams).sampleCoins =
      fun i => pure (Fin.cases (motive := fun i => Coins i) [] (fun _ => ()) i) := by
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  change BitString.sampleList (leakyAndGarbling.coins n ()) = pure []
  simp [Scheme.coins, leakyAndGarbling, BitString.sampleList]

/-- Real-vs-real advantage-`1` break when OT leaks the receiver's choice bit
(`transparentChoiceOTProtocol`): distinguishes real executions on `(false, false)` vs
`(false, true)` and refutes `< 1` bounds over arbitrary `{Within}`. -/
private theorem not_transparentOT_composed_indistinguishableWithin_lt {Resource : Type*}
    (Within : ℕ → Resource → _ → Prop) {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r otLeakChoiceDistinguisher) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
        (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
            transparentChoiceOTProtocol)
          (fun _ => noOracleWorld) (fun _ => {0}) (fun _ => andInput false false))
        (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
            transparentChoiceOTProtocol)
          (fun _ => noOracleWorld) (fun _ => {0}) (fun _ => andInput false true))
        Within ε := by
  have hreal : ∀ b : Bool,
      composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
          transparentChoiceOTProtocol)
        (fun _ => noOracleWorld) (fun _ => {0}) (fun _ => andInput false b)
        otLeakChoiceDistinguisher n =
        PMF.pure b := by
    intro b
    unfold composeOuterRealGame composedProtocol
    erw [Protocol.realJoint_compose_eq_kernelRun]
    rw [protocol_leakyAnd_sampleCoins, ProbComp.eval_pi_pure, PMF.pure_bind]
    simp only [protocol, oneSidedProtocol, Composition.kernelRun, Protocol.realJoint]
    erw [Protocol.evalWith_eq]
    dsimp only [transparentChoiceOTProtocol]
    rw [ProbComp.eval_pi_pure, PMF.pure_bind]
    erw [Steps.evalWith_message, Steps.evalWith_message, Steps.evalWith_done]
    simp only [PMF.map, Function.comp_def]
    repeat erw [PMF.pure_bind]
    simp only [otLeakChoiceDistinguisher, transferQuery, andInput,
      Round.deliverMessage, Fin.cases_zero, Fin.cases_succ]
    erw [ProbComp.eval_pure]
    cases b <;> rfl
  have hadv : Game.advantage
      (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
          transparentChoiceOTProtocol)
        (fun _ => noOracleWorld) (fun _ => {0}) (fun _ => andInput false false)
        otLeakChoiceDistinguisher n)
      (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
          transparentChoiceOTProtocol)
        (fun _ => noOracleWorld) (fun _ => {0}) (fun _ => andInput false true)
        otLeakChoiceDistinguisher n) = 1 := by
    rw [hreal false, hreal true]
    simp [Game.advantage, Game.succProbability]
  exact Game.IndistinguishableWithin.not_of_lt n r otLeakChoiceDistinguisher hw
    (lt_of_lt_of_eq hε hadv.symm)

private def garbleTokenLeakDistinguisher :
    ∀ (_n : ℕ), ((i : ({1} : Finset (Fin 2))) →
      PartyView (Input andParams) (Schedule.ComposedCoins (fun _ => fun _ => Unit) Coins
        (schedule andParams)) (Schedule.compose (fun _ => faithfulOTSchedule)
        (schedule andParams)) i) × ((i : Fin 2) → List Bool) → ProbComp Bool :=
  fun _ ⟨v, _⟩ =>
    let view1 : PartyView (Input andParams)
        (Schedule.ComposedCoins (fun _ => fun _ => Unit) Coins (schedule andParams))
        (Schedule.compose (fun _ => faithfulOTSchedule) (schedule andParams)) 1 :=
      v ⟨1, by decide⟩
    let ⟨msg, _⟩ := view1.received
    pure (((msg rfl).labels.headD []).headD false)

/-- Real-vs-real advantage-`1` break when garbling leaks input wire bits (`leakyAndGarbling`):
distinguishes real executions on `(false, false)` vs `(true, false)` (matching `AND` output
`[false]`) and refutes `< 1` bounds over arbitrary `{Within}`. -/
private theorem not_leakyGarbling_composed_indistinguishableWithin_lt {Resource : Type*}
    (Within : ℕ → Resource → _ → Prop) {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r garbleTokenLeakDistinguisher) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
        (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
            faithfulOneBitOTProtocol)
          (fun _ => noOracleWorld) (fun _ => {1}) (fun _ => andInput false false))
        (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
            faithfulOneBitOTProtocol)
          (fun _ => noOracleWorld) (fun _ => {1}) (fun _ => andInput true false))
        Within ε := by
  have hreal : ∀ b : Bool,
      composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
          faithfulOneBitOTProtocol)
        (fun _ => noOracleWorld) (fun _ => {1}) (fun _ => andInput b false)
        garbleTokenLeakDistinguisher n =
        PMF.pure b := by
    intro b
    unfold composeOuterRealGame composedProtocol
    erw [Protocol.realJoint_compose_eq_kernelRun]
    rw [protocol_leakyAnd_sampleCoins, ProbComp.eval_pi_pure, PMF.pure_bind]
    simp only [protocol, oneSidedProtocol, Composition.kernelRun, Protocol.realJoint]
    erw [Protocol.evalWith_eq]
    dsimp only [faithfulOneBitOTProtocol]
    rw [ProbComp.eval_pi_pure, PMF.pure_bind]
    erw [Steps.evalWith_message, Steps.evalWith_done]
    simp only [PMF.map, Function.comp_def]
    repeat erw [PMF.pure_bind]
    simp only [garbleTokenLeakDistinguisher, garblerMessage, leakyAndGarbling, projectiveToken,
      BitString.listRow, andInput, ProbComp.eval_pure, Round.deliverMessage]
    cases b <;> rfl
  have hadv : Game.advantage
      (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
          faithfulOneBitOTProtocol)
        (fun _ => noOracleWorld) (fun _ => {1}) (fun _ => andInput false false)
        garbleTokenLeakDistinguisher n)
      (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
          faithfulOneBitOTProtocol)
        (fun _ => noOracleWorld) (fun _ => {1}) (fun _ => andInput true false)
        garbleTokenLeakDistinguisher n) = 1 := by
    rw [hreal false, hreal true]
    simp [Game.advantage, Game.succProbability]
  exact Game.IndistinguishableWithin.not_of_lt n r garbleTokenLeakDistinguisher hw
    (lt_of_lt_of_eq hε hadv.symm)

/-- Party-`0` simulator for `faithfulOneBitOTProtocol`: party `0` receives no messages in
`faithfulOTSchedule`, so its view is determined solely by its own input. -/
private def faithfulOTGarblerSim (_n : ℕ) (_ : Unit) (J : Finset (Fin 2)) :
    CoalitionSimulator faithfulOTSchedule ((batchOTSpec 1 (List Bool)).Query ()) (fun _ => Unit)
      ((batchOTSpec 1 (List Bool)).Answer ()) J :=
  fun qI _ => pure fun i =>
    { input := qI i
      coins := ()
      received := match i.val with
        | 0 => ⟨fun h0 => absurd h0 (by decide), ()⟩
        | 1 => ⟨fun _ _ _ => [], ()⟩ }

private theorem faithfulOT_garbler_perfect
    (q : (i : Fin 2) → (batchOTSpec 1 (List Bool)).Query () i)
    (n : ℕ)
    (D : ((i : Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0}) →
        PartyView ((batchOTSpec 1 (List Bool)).Query ()) (fun _ => Unit) faithfulOTSchedule i) ×
      ((i : Fin 2) → (batchOTSpec 1 (List Bool)).Answer () i) → ProbComp Bool) :
    Game.advantage
      (composeOuterIdealGame (fun _ => batchOTFunctionality 1 (List Bool))
        (fun _ => Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0})
        (fun k => faithfulOTGarblerSim k () _) (fun _ => q) (fun _ => D) n)
      (composeOuterRealGame (fun _ => faithfulOneBitOTProtocol) (fun _ => noOracleWorld)
        (fun _ => Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0})
        (fun _ => q) (fun _ => D) n) = 0 := by
  have heq :
      composeOuterIdealGame (fun _ => batchOTFunctionality 1 (List Bool))
        (fun _ => Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0})
        (fun k => faithfulOTGarblerSim k () _) (fun _ => q) (fun _ => D) n =
      composeOuterRealGame (fun _ => faithfulOneBitOTProtocol) (fun _ => noOracleWorld)
        (fun _ => Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0})
        (fun _ => q) (fun _ => D) n := by
    unfold composeOuterIdealGame composeOuterRealGame
    erw [ProbComp.eval_bind, eval_idealJoint]
    simp only [batchOTFunctionality, faithfulOTGarblerSim, Protocol.realJoint]
    erw [Protocol.evalWith_eq]
    dsimp only [faithfulOneBitOTProtocol]
    rw [ProbComp.eval_pi_pure, PMF.pure_bind]
    erw [Steps.evalWith_message, Steps.evalWith_done]
    simp only [PMF.map, Function.comp_def]
    repeat erw [ProbComp.eval_pure]
    repeat erw [PMF.pure_bind]
    refine congrArg (fun p => ProbComp.eval (D p)) ?_
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · have hi0 : i.val = 0 := by simpa [Composition.subCoalition] using i.property
      ext
      · rfl
      · rcases i with ⟨i, hi⟩
        dsimp only at hi0
        subst hi0
        refine Prod.ext (funext fun h => by simp at h) rfl
    · fin_cases j <;> rfl
  rw [heq, Game.advantage_self]

/-- Non-vacuous positive instantiation of
`composedProtocol_garbler_indistinguishableWithin_of_transfer`: composing `leakyAndGarbling` with
`faithfulOneBitOTProtocol` achieves `0` advantage against a corrupted garbler (`{0}`) for all
`0 < n` and all distinguishers. -/
private theorem yao_faithfulOT_garbler_composed_concrete (x₀ x₁ : Bool) :
    ∃ S₂ : ∀ (_n : ℕ), (_ : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator faithfulOTSchedule ((batchOTSpec 1 (List Bool)).Query ())
        (fun _ => Unit) ((batchOTSpec 1 (List Bool)).Answer ()) J,
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun _ => functionality leakyAndGarbling andParams) (fun _ => {0})
        (fun n => composeSim (protocol leakyAndGarbling n andParams)
          (garblerSim leakyAndGarbling n andParams) (S₂ n)) (fun _ => andInput x₀ x₁))
      (composeOuterRealGame (fun n => composedProtocol leakyAndGarbling n andParams
          faithfulOneBitOTProtocol)
        (fun _ => noOracleWorld) (fun _ => {0}) (fun _ => andInput x₀ x₁))
      (fun n (_ : Unit) _ => 0 < n ∧ True) (fun _ _ => 0) :=
  ⟨faithfulOTGarblerSim,
   composedProtocol_garbler_indistinguishableWithin_of_transfer rfl leakyAndGarbling_correct
     (fun _ => andParams) (fun _ => faithfulOneBitOTProtocol) (fun _ => noOracleWorld)
     faithfulOTGarblerSim (fun _ => andInput x₀ x₁) (fun _ (_ : Unit) _ => True)
     (fun _ (_ : Unit) _ => True) (fun _ r => r) (fun _ _ => 0)
     (fun n _ r_coins D_OT _ _ _ =>
       le_of_eq (faithfulOT_garbler_perfect
         (transferQueries n andParams (andInput x₀ x₁) r_coins) n (D_OT n)))
     (fun _ _ _ _ _ _ _ => trivial)⟩

/-- Client test instantiating `composedProtocol_evaluator_indistinguishableWithin_of_transfer` over
adversary-family-indexed `prvSimGame` and lifting the `0 < n`-guarded `IndistinguishableWithin`
garbler bound to asymptotic `Game.Indistinguishable` via `Filter.eventually_gt_atTop 0`. -/
private theorem yao_evaluator_prvSim_and_asymptotic_bridge (x₀ x₁ : Bool) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun _ => functionality leakyAndGarbling andParams) (fun _ => {1})
        (fun n => composeSim (protocol leakyAndGarbling n andParams)
          (evaluatorSim leakyAndGarbling (SideInfo.circ leakyAndGarbling)
            (fun _ _ _ => pure ⟨[], [], []⟩) n andParams) (faithfulOTGarblerSim n))
        (fun _ => andInput x₀ x₁))
      (composeOuterRealGame (fun n => composedProtocol leakyAndGarbling n andParams
          faithfulOneBitOTProtocol)
        (fun _ => noOracleWorld) (fun _ => {1}) (fun _ => andInput x₀ x₁))
      (fun n (_ : Unit) _ => 0 < n ∧ True) (fun _ _ => (1 : ℝ≥0) + 1) ∧
    ∃ S₂ : ∀ (_n : ℕ), (_ : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator faithfulOTSchedule ((batchOTSpec 1 (List Bool)).Query ())
        (fun _ => Unit) ((batchOTSpec 1 (List Bool)).Answer ()) J,
    Game.Indistinguishable
      (composeOuterIdealGame (fun _ => functionality leakyAndGarbling andParams) (fun _ => {0})
        (fun n => composeSim (protocol leakyAndGarbling n andParams)
          (garblerSim leakyAndGarbling n andParams) (S₂ n)) (fun _ => andInput x₀ x₁))
      (composeOuterRealGame (fun n => composedProtocol leakyAndGarbling n andParams
          faithfulOneBitOTProtocol)
        (fun _ => noOracleWorld) (fun _ => {0}) (fun _ => andInput x₀ x₁))
      (fun _ => True) := by
  refine ⟨composedProtocol_evaluator_indistinguishableWithin_of_transfer rfl
    leakyAndGarbling_correct (fun _ => andParams) (SideInfo.circ leakyAndGarbling)
    (fun _ _ _ => pure ⟨[], [], []⟩) (fun _ => faithfulOneBitOTProtocol) (fun _ => noOracleWorld)
    faithfulOTGarblerSim (fun _ => andInput x₀ x₁) (fun _ (_ : Unit) _ => True)
    (fun (_ : ℕ) (_ : Unit) (_ : ℕ → PrvSimAdversary Unit Unit) => True)
    (fun _ (_ : Unit) _ => True) (fun _ r => r) (fun _ r => r) (fun _ _ => 1) (fun _ _ => 1)
    (fun _ _ _ _ => Game.advantage_le_one _ _) (fun _ _ _ _ _ _ _ => Game.advantage_le_one _ _)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial), ?_⟩
  obtain ⟨S₂, hconc⟩ := yao_faithfulOT_garbler_composed_concrete x₀ x₁
  exact ⟨S₂, hconc.indistinguishable (fun (_ : ℕ → Unit) => True)
    (fun _ _ =>
      ⟨fun _ => (), trivial, (Filter.eventually_gt_atTop 0).mono fun _ hn => ⟨hn, trivial⟩⟩)
    (fun _ _ => negligible_zero)⟩

private theorem yao_transparentOT_and_leakyGarbling_broken (n : ℕ) :
    leakyAndGarbling.Correct ∧
    ¬ Game.IndistinguishableWithin
        (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
            transparentChoiceOTProtocol)
          (fun _ => noOracleWorld) (fun _ => {0}) (fun _ => andInput false false))
        (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
            transparentChoiceOTProtocol)
          (fun _ => noOracleWorld) (fun _ => {0}) (fun _ => andInput false true))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
        (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
            faithfulOneBitOTProtocol)
          (fun _ => noOracleWorld) (fun _ => {1}) (fun _ => andInput false false))
        (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
            faithfulOneBitOTProtocol)
          (fun _ => noOracleWorld) (fun _ => {1}) (fun _ => andInput true false))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨leakyAndGarbling_correct,
   not_transparentOT_composed_indistinguishableWithin_lt (fun _ _ _ => True) n () trivial
     (by norm_num),
   not_leakyGarbling_composed_indistinguishableWithin_lt (fun _ _ _ => True) n () trivial
     (by norm_num)⟩

end Cslib.Crypto.Protocols.ConcreteMpcYaoPlainCompositionTests
