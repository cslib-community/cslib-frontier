/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.Composition
public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameOverhead
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.PairSampler.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Paid native sampling for the modular leveled game

The preparer writes the primitive and adversary parameters, the padded choice offset, and the
full tape allocation in unary. A fair-coin machine keeps the framed parameters, replaces the
unary allocation by fresh bits, and replays the original modular game. In either challenge
world its output law includes the modular selector bias, the message swap and the tagged guess.

## Main results

* `Cslib.Crypto.Homomorphic.Leveled.modLeveledGameMachine_spec` charges explicit preparer and
  replay clocks, including both buffered handoffs. Only allocated replay inputs need certificates.
* `Cslib.Crypto.Homomorphic.Leveled.exists_modLeveledGameMachine` constructs machines from the
  native strict-PPT witnesses of the original game.
-/

public section

namespace Cslib.Crypto.Homomorphic.Leveled

open Probability Turing Turing.MultiTapeTM Turing.MultiTapePTM

/-- Framed game metadata followed by one unary bit for each allocated coin. -/
abbrev encModLeveledSamplerInput := encProd encModLeveledGameParameters encUnary

/-- The preparer's output pairs the original modular game's metadata with its full unary coin
allocation. The metadata includes the padded choice length needed to locate the challenge. -/
@[expose] def ModLeveledGameParameters.sampleInput
    (i D C qK qE qCh qGu : ℕ → ℕ) (n : ℕ) : ModLeveledGameParameters × ℕ :=
  (prepare ⟨n, i n, D n, C n, qK n, qE n⟩ (qCh n) (qGu n),
    modLeveledGameCoinBudget (i n) (D n) (C n) (qK n) (qE n) (qCh n) (qGu n))

/-- Prepare the metadata and full unary tape allocation from the component widths. -/
@[fun_prop] theorem ModLeveledGameParameters.computableInPolyTime_sampleInput
    {i D C qK qE qCh qGu : ℕ → ℕ}
    (hi : ComputableInPolyTime i encUnary encUnary) (hD : ComputableInPolyTime D encUnary encUnary)
    (hC : ComputableInPolyTime C encUnary encUnary) (hK : ComputableInPolyTime qK encUnary encUnary)
    (hE : ComputableInPolyTime qE encUnary encUnary)
    (hCh : ComputableInPolyTime qCh encUnary encUnary)
    (hGu : ComputableInPolyTime qGu encUnary encUnary) :
    ComputableInPolyTime (sampleInput i D C qK qE qCh qGu) encUnary
      encModLeveledSamplerInput := by
  unfold sampleInput prepare modLeveledGameCoinBudget modLeveledChooseCoinBudget
    leveledGuessCoinBudget
  fun_prop

section Replay

variable {E : Scheme} {adversary : Encryption.Adversary}
  {evalK : ℕ → List Bool → List Bool × List Bool}
  {evalE : (ℕ × List Bool × Bool) → List Bool → List Bool}
  {evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool}
  {evalGu : (ℕ × List Bool × List Bool) → List Bool → Bool}
  {i D C qK qE qCh qGu : ℕ → ℕ}

/-- Execution of the original game with its actual prepared replay on allocated tapes. Native
time includes the preparer, both handoffs, one pass of the sampler and the replay. Space
bounds all prefixes of the composed machine. The bounded component laws imply the exact game
distribution and cover correlated choices and challenges in either world. -/
theorem modLeveledGameMachine_spec {kp kr : ℕ} {P R : Type}
    (preparer : MultiTapeTM kp Bool P) (replay : MultiTapeTM kr Bool R) (world : Bool)
    {n pkBound ctBound stateBound tp sp tr sr : ℕ}
    (hp : preparer.ComputesInTimeAndSpace (encUnary n)
      (encModLeveledSamplerInput
        (ModLeveledGameParameters.sampleInput i D C qK qE qCh qGu n)) tp sp)
    (hr : let data := ModLeveledGameParameters.sampleInput i D C qK qE qCh qGu n
      ∀ tape : List Bool, tape.length = data.2 →
        replay.ComputesInTimeAndSpace (encModLeveledReplay (data.1, tape))
          (encBool (data.1.replay evalK evalE evalCh evalGu world tape)) tr sr)
    (hkey : ProbComp.eval (E.keyGen n) = (BitString.uniformList (qK n)).map (evalK n))
    (hkeys : ∀ key ∈ (ProbComp.eval (E.keyGen n)).support,
      key.1.length ≤ pkBound ∧ key.2.length ≤ C n)
    (hencrypt : ∀ pk, pk.length ≤ pkBound → ∀ message,
      ProbComp.eval (E.encrypt n pk message) =
        (BitString.uniformList (qE n)).map (evalE (n, pk, message)) ∧
      ∀ ciphertext ∈ (ProbComp.eval (E.encrypt n pk message)).support, ciphertext.length ≤ ctBound)
    (hchoose : ∀ artifact, (encPublicKey artifact).length ≤
        publicKeyLengthBound (D n) (C n) pkBound ctBound →
      ProbComp.eval (adversary.choose n (encPublicKey artifact)) =
        (BitString.uniformList (qCh n)).map (evalCh (n, encPublicKey artifact)) ∧
      ∀ chosen ∈ (ProbComp.eval (adversary.choose n (encPublicKey artifact))).support,
        chosen.2.length ≤ stateBound)
    (hguess : ∀ state ciphertext, state.length ≤ stateBound → ciphertext.length ≤ ctBound + 1 →
      ProbComp.eval (adversary.guess n state ciphertext) =
        (BitString.uniformList (qGu n)).map (evalGu (n, state, ciphertext))) :
    let data := ModLeveledGameParameters.sampleInput i D C qK qE qCh qGu n
    let width := (delimit (encModLeveledGameParameters data.1)).length + data.2
    let time := 2 * tp + 4 + 2 * (width + 1) + 4 + tr
    let replaySpace := (kr + 2) * (2 * max sr (width + 2) + 1)
    let machine := sampleAndReplay preparer replay
    (∀ final ∈ (ProbComp.eval
      (machine.runClosedConfigFrom time (machine.initialConfig (encUnary n)))).support,
      final.tapes.state = none) ∧
    ProbComp.eval (machine.runClosed time (encUnary n)) =
      (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (modLeveledAdversary E i D C adversary) world n)).map encBool ∧
    machine.toNTM.RunsInSpace (encUnary n)
      ((kr + 2 + kp + 2) * (2 * max (max sp replaySpace) (width + 2) + 1)) := by
  let data := ModLeveledGameParameters.sampleInput i D C qK qE qCh qGu n
  have h := comp_pairSampler_of_computesInTimeAndSpace preparer replay
    (y := encModLeveledGameParameters data.1) (budget := data.2)
    (f := fun w => encBool (data.1.replay evalK evalE evalCh evalGu world w)) hp hr
  refine ⟨h.1, ?_, h.2.2⟩
  rw [eval_game_modLeveledAdversary_eq_map_coins E adversary evalK evalE evalCh evalGu
    i D C qK qE qCh qGu world n pkBound hkey hkeys hencrypt hchoose hguess, PMF.map_comp]
  exact h.2.1.trans (congrArg (fun g => (BitString.uniformList data.2).map g)
    (funext fun w => congrArg encBool (ModLeveledGameParameters.replay_prepare
      evalK evalE evalCh evalGu i D C qK qE qCh qGu world n w)))

end Replay

/-- Native strict-PPT scheme and adversary components give actual finite preparer and replay
tables for each world of the original modular game. Preparation uses its own polynomial time
and space bounds on the unary security parameter; replay uses separate bounds on the full
sampled input length. This realization uses total polynomial-time replay, including recomputing
its allocation functions, in its charged replay clock. -/
theorem exists_modLeveledGameMachine {E : Scheme}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
      (fun (n, pk, bit) => E.encrypt n pk bit))
    {adversary : Encryption.Adversary} (hadversary : adversary.IsPPT)
    {width coins budget capacity : ℕ → ℕ}
    (hwidth : ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support → keys.2.length = width n)
    (hcapacity_le : ∀ n, width n ≤ capacity n)
    (hcoins : ComputableInPolyTime coins encUnary encUnary)
    (hbudget : ComputableInPolyTime budget encUnary encUnary)
    (hcapacity : ComputableInPolyTime capacity encUnary encUnary) :
    let depth := fun n => 2 * budget n
    ∃ (qK qE qCh qGu : ℕ → ℕ)
      (kp : ℕ) (P : Type) (_ : Finite P) (preparer : MultiTapeTM kp Bool P) (tp sp : ℕ → ℕ),
      PolynomiallyBounded tp ∧ PolynomiallyBounded sp ∧
      PolynomiallyBounded (fun n => modLeveledGameCoinBudget (coins n) (depth n) (capacity n)
        (qK n) (qE n) (qCh n) (qGu n)) ∧ ∀ world,
      ∃ (kr : ℕ) (R : Type) (_ : Finite R) (replay : MultiTapeTM kr Bool R) (tr sr : ℕ → ℕ),
      PolynomiallyBounded tr ∧ PolynomiallyBounded sr ∧ ∀ n,
      let data := ModLeveledGameParameters.sampleInput coins depth capacity qK qE qCh qGu n
      let W := (delimit (encModLeveledGameParameters data.1)).length + data.2
      let time := 2 * tp n + 4 + 2 * (W + 1) + 4 + tr W
      let replaySpace := (kr + 2) * (2 * max (sr W) (W + 2) + 1)
      let machine := sampleAndReplay preparer replay
      preparer.ComputesInTimeAndSpace (encUnary n)
        (encModLeveledSamplerInput data) (tp n) (sp n) ∧
      (∀ final ∈ (ProbComp.eval
        (machine.runClosedConfigFrom time (machine.initialConfig (encUnary n)))).support,
        final.tapes.state = none) ∧
      ProbComp.eval (machine.runClosed time (encUnary n)) =
        (ProbComp.eval (Encryption.game E.keyGen E.encrypt
          (modLeveledAdversary E coins depth capacity adversary) world n)).map encBool ∧
      machine.toNTM.RunsInSpace (encUnary n)
        ((kr + 2 + kp + 2) * (2 * max (max (sp n) replaySpace) (W + 2) + 1)) := by
  let depth := fun n => 2 * budget n
  obtain ⟨qK, qE, qCh, qGu, eval, hK, hE, hCh, hGu, heval, hbudgetPoly, hgame⟩ :=
    exists_modLeveledGame_coin_evaluator hkeyGen hencrypt hadversary hwidth hcapacity_le
      hcoins hbudget hcapacity
  let data := ModLeveledGameParameters.sampleInput coins depth capacity qK qE qCh qGu
  obtain ⟨tp, sp, htp, hsp, kp, P, hP, preparer, hp⟩ :=
    ModLeveledGameParameters.computableInPolyTime_sampleInput hcoins
      (show ComputableInPolyTime depth encUnary encUnary by unfold depth; fun_prop)
      hcapacity hK hE hCh hGu
  refine ⟨qK, qE, qCh, qGu, kp, P, hP, preparer, tp, sp, htp, hsp, hbudgetPoly, fun world => ?_⟩
  have hmeta := ComputableInPolyTime.fst encModLeveledGameParameters encBits
  have hn := encModLeveledPrimitiveParameters_n_polyTime
    (encModLeveledGameParameters_primitive_polyTime hmeta)
  obtain ⟨tr, sr, htr, hsr, kr, R, hR, replay, hr⟩ :=
    (heval world).comp (hn.prod (ComputableInPolyTime.snd encModLeveledGameParameters encBits))
  refine ⟨kr, R, hR, replay, tr, sr, htr, hsr, fun n => ?_⟩
  let W := (delimit (encModLeveledGameParameters (data n).1)).length + (data n).2
  have hprep : preparer.ComputesInTimeAndSpace (encUnary n)
      (encModLeveledSamplerInput (data n)) (tp n) (sp n) := by
    simpa only [encUnary_apply, List.length_replicate] using hp n
  have h := comp_pairSampler_of_computesInTimeAndSpace preparer replay
    (y := encModLeveledGameParameters (data n).1) (budget := (data n).2)
    (f := fun w => encBool (eval world n w)) (tr := tr W) (sr := sr W) hprep (fun w hw => by
      have hlength : (encModLeveledReplay ((data n).1, w)).length = W := by
        change (delimit (encModLeveledGameParameters (data n).1) ++ w).length = _
        rw [List.length_append, hw]
      rw [← hlength]
      exact hr ((data n).1, w))
  refine ⟨hprep, h.1, ?_, h.2.2⟩
  rw [hgame world n, PMF.map_comp]
  exact h.2.1

end Cslib.Crypto.Homomorphic.Leveled
