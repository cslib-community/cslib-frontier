/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.Runtime
public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.ParticipatingLaw
public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.AllocatedMachine

/-! # Finite machines for the modular leveled game at its component clocks

The same finite preparer writes the allocated metadata and unary coin budget for both
challenge worlds. In each world a fixed finite replay table follows the fair-coin sampler.
The participating-input theorem uses scalar ceilings on the actual callbacks of the sampled
execution. A companion also accepts uniform ceilings on the bounded input domains.
The support halts at the stated time and the nondeterministic workspace bound covers every
prefix, including preparation, sampling and both buffered handoffs.
-/

public section

namespace Cslib.Crypto.Homomorphic.Leveled

open Probability Turing Turing.MultiTapeTM Turing.MultiTapePTM ModLeveledGameParameters

private theorem exists_paid_of_run
    {E : Scheme} {adv : Encryption.Adversary}
    {evalK : ℕ → List Bool → List Bool × List Bool}
    {evalE : (ℕ × List Bool × Bool) → List Bool → List Bool}
    {evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool}
    {evalGu : (ℕ × List Bool × List Bool) → List Bool → Bool}
    {i D C qK qE qCh qGu tp sp T S : ℕ → ℕ}
    (prep : ComputableInO (sampleInput i D C qK qE qCh qGu) encUnary
      encModLeveledSamplerInput tp sp)
    (hr : ∀ world, ComputableInO (fun a : ModLeveledAllocatedTape i D C qK qE qCh qGu =>
      modLeveledGameCoins evalK evalE evalCh evalGu i D C qK qE qCh qGu world a.n a.tape)
      (encModLeveledAllocatedTape i D C qK qE qCh qGu) encBool (fun a => T a.n) (fun a => S a.n))
    (law : ∀ world n, ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (modLeveledAdversary E i D C adv) world n) =
      (BitString.uniformList (sampleInput i D C qK qE qCh qGu n).2).map
        (modLeveledGameCoins evalK evalE evalCh evalGu i D C qK qE qCh qGu world n)) :
    ∃ (cp kp : ℕ) (P : Type) (_ : Finite P) (preparer : MultiTapeTM kp Bool P),
      (∀ n, preparer.ComputesInTimeAndSpace (encUnary n)
        (encModLeveledSamplerInput (sampleInput i D C qK qE qCh qGu n))
        (cp * (tp n + 1)) (cp * (sp n + 1))) ∧
      ∀ world, ∃ (cr kr : ℕ) (R : Type) (_ : Finite R) (replay : MultiTapeTM kr Bool R), ∀ n,
      let data := sampleInput i D C qK qE qCh qGu n
      let width := (delimit (encModLeveledGameParameters data.1)).length + data.2
      let time := 2 * (cp * (tp n + 1)) + 4 + 2 * (width + 1) + 4 + cr * (T n + 1)
      let replayCells := (kr + 2) * (2 * max (cr * (S n + 1)) (width + 2) + 1)
      let machine := sampleAndReplay preparer replay
      (∀ final ∈ (ProbComp.eval
        (machine.runClosedConfigFrom time (machine.initialConfig (encUnary n)))).support,
        final.tapes.state = none) ∧
      ProbComp.eval (machine.runClosed time (encUnary n)) =
        (ProbComp.eval (Encryption.game E.keyGen E.encrypt (modLeveledAdversary E i D C adv)
          world n)).map encBool ∧
      machine.toNTM.RunsInSpace (encUnary n)
        ((kr + 2 + kp + 2) * (2 * max (max (cp * (sp n + 1)) replayCells) (width + 2) + 1)) := by
  obtain ⟨cp, ⟨kp, P, hP, preparer, hprep⟩, _⟩ := prep
  refine ⟨cp, kp, P, hP, preparer, hprep, ?_⟩
  intro world
  obtain ⟨cr, ⟨kr, R, hR, replay, hrun⟩, _⟩ := hr world
  refine ⟨cr, kr, R, hR, replay, ?_⟩
  intro n
  let data := sampleInput i D C qK qE qCh qGu n
  let f := modLeveledGameCoins evalK evalE evalCh evalGu i D C qK qE qCh qGu world n
  have h := comp_pairSampler_of_computesInTimeAndSpace preparer replay
    (y := encModLeveledGameParameters data.1) (budget := data.2)
    (tr := cr * (T n + 1)) (sr := cr * (S n + 1))
    (f := fun tape => encBool (f tape)) (hprep n) (fun tape ht => hrun ⟨n, tape, ht⟩)
  refine ⟨h.1, ?_, h.2.2⟩
  rw [law world n, PMF.map_comp]
  exact h.2.1

/-- Uniform paid machine realization of the original modular game. One primitive polynomial
works before choosing the evaluators, either world or the security parameter. The fixed
preparer and replay constants multiply their respective native bounds. Encryption multiplicity
appears in the time clock, while the workspace clock takes the peak component workspace. -/
theorem exists_modLeveledGameMachine_of_bounded_domains :
    ∃ F : ℕ → ℕ, PolynomiallyBounded F ∧
    ∀ (E : Scheme) (adv : Encryption.Adversary)
      (evalK : ℕ → List Bool → List Bool × List Bool)
      (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
      (evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool)
      (evalGu : (ℕ × List Bool × List Bool) → List Bool → Bool)
      (i D C qK qE qCh qGu K L V : ℕ → ℕ)
      (TK SK : ℕ × List Bool → ℕ) (TE SE : (ℕ × List Bool × Bool) × List Bool → ℕ)
      (TC SC : (ℕ × List Bool) × List Bool → ℕ)
      (TG SG : (ℕ × List Bool × List Bool) × List Bool → ℕ)
      (tK sK tE sE tCh sCh tGu sGu tp sp : ℕ → ℕ),
    let m := fun n => (⟨n, i n, D n, C n, qK n, qE n⟩ : ModLeveledPrimitiveParameters)
    ComputableInO (sampleInput i D C qK qE qCh qGu) encUnary encModLeveledSamplerInput tp sp →
    ComputableInO (fun x => evalK x.1 x.2) (encProd encUnary encBits) (encProd encBits encBits)
      TK SK →
    ComputableInO (fun x => evalE x.1 x.2) encBitEncryptionSeed encBits TE SE →
    ComputableInO (fun x => evalCh x.1 x.2) encChooseCoinsInput
      (Encryption.encChoiceOut encBool) TC SC →
    ComputableInO (fun x => evalGu x.1 x.2) (encProd (encKeyedInput encBits) encBits)
      encBool TG SG →
    (∀ n, ProbComp.eval (E.keyGen n) = (BitString.uniformList (qK n)).map (evalK n)) →
    (∀ n (seed : List Bool), seed.length = qK n →
      TK (n, seed) ≤ tK n ∧ SK (n, seed) ≤ sK n) →
    (∀ n, ModLeveledGuessInput.ComponentBounds E adv (m n) (K n) (L n) (qCh n) (qGu n)
      (V n) (tCh n) (tE n) (tGu n) evalCh evalE TC TE TG) →
    (∀ n, ModLeveledGuessInput.ComponentBounds E adv (m n) (K n) (L n) (qCh n) (qGu n)
      (V n) (sCh n) (sE n) (sGu n) evalCh evalE SC SE SG) →
    (∀ n (state ct : List Bool), state.length ≤ V n → ct.length ≤ L n + 1 →
      ProbComp.eval (adv.guess n state ct) = (BitString.uniformList (qGu n)).map
        (evalGu (n, state, ct))) →
    ∃ (cp kp : ℕ) (P : Type) (_ : Finite P) (preparer : MultiTapeTM kp Bool P),
      (∀ n, preparer.ComputesInTimeAndSpace (encUnary n)
        (encModLeveledSamplerInput (sampleInput i D C qK qE qCh qGu n))
        (cp * (tp n + 1)) (cp * (sp n + 1))) ∧
      ∀ world, ∃ (cr kr : ℕ) (R : Type) (_ : Finite R) (replay : MultiTapeTM kr Bool R), ∀ n,
      let data := sampleInput i D C qK qE qCh qGu n
      let width := (delimit (encModLeveledGameParameters data.1)).length + data.2
      let replayTime := allocatedCost F true (m n) (qCh n) (qGu n) (K n) (L n) (V n)
        (tK n) (tE n) (tCh n) (tGu n)
      let replaySpace := allocatedCost F false (m n) (qCh n) (qGu n) (K n) (L n) (V n)
        (sK n) (sE n) (sCh n) (sGu n)
      let time := 2 * (cp * (tp n + 1)) + 4 + 2 * (width + 1) + 4 + cr * (replayTime + 1)
      let replayCells := (kr + 2) * (2 * max (cr * (replaySpace + 1)) (width + 2) + 1)
      let machine := sampleAndReplay preparer replay
      (∀ final ∈ (ProbComp.eval
        (machine.runClosedConfigFrom time (machine.initialConfig (encUnary n)))).support,
        final.tapes.state = none) ∧
      ProbComp.eval (machine.runClosed time (encUnary n)) =
        (ProbComp.eval (Encryption.game E.keyGen E.encrypt (modLeveledAdversary E i D C adv)
          world n)).map encBool ∧
      machine.toNTM.RunsInSpace (encUnary n)
        ((kr + 2 + kp + 2) * (2 * max (max (cp * (sp n + 1)) replayCells) (width + 2) + 1)) := by
  obtain ⟨F, hF, replayBound⟩ := exists_modLeveledGame_replay_bound_of_bounded_domains
  refine ⟨F, hF, ?_⟩
  intro E adv evalK evalE evalCh evalGu i D C qK qE qCh qGu K L V TK SK TE SE TC SC TG SG
    tK sK tE sE tCh sCh tGu sGu tp sp m prep key encrypt choose guess keyLaw keyClock
    timeBounds spaceBounds guessLaw
  have hr := replayBound E adv evalK evalE evalCh evalGu i D C qK qE qCh qGu K L V
    TK SK TE SE TC SC TG SG tK sK tE sE tCh sCh tGu sGu key encrypt choose guess
    keyLaw keyClock timeBounds spaceBounds
  apply exists_paid_of_run prep hr
  intro world n
  have h := timeBounds n
  exact eval_game_modLeveledAdversary_eq_map_coins E adv evalK evalE evalCh evalGu
    i D C qK qE qCh qGu world n (K n) (keyLaw n) h.keys h.encrypt h.choose (guessLaw n)

/-- A single paid preparer and two finite replay machines realize the original modular game
at native time and workspace ceilings over the actual callback arguments of either world.
The workspace claim covers every prefix of preparation, sampling and replay. -/
theorem exists_modLeveledGameMachine_of_component_clocks :
    ∃ F : ℕ → ℕ, PolynomiallyBounded F ∧
    ∀ (E : Scheme) (adv : Encryption.Adversary)
      (evalK : ℕ → List Bool → List Bool × List Bool)
      (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
      (evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool)
      (evalGu : (ℕ × List Bool × List Bool) → List Bool → Bool)
      (i D C qK qE qCh qGu K L V : ℕ → ℕ)
      (TK SK : ℕ × List Bool → ℕ) (TE SE : (ℕ × List Bool × Bool) × List Bool → ℕ)
      (TC SC : (ℕ × List Bool) × List Bool → ℕ)
      (TG SG : (ℕ × List Bool × List Bool) × List Bool → ℕ)
      (tK sK tE sE tCh sCh tGu sGu tp sp : ℕ → ℕ),
    let m := fun n => (⟨n, i n, D n, C n, qK n, qE n⟩ : ModLeveledPrimitiveParameters)
    ComputableInO (sampleInput i D C qK qE qCh qGu) encUnary encModLeveledSamplerInput tp sp →
    ComputableInO (fun x => evalK x.1 x.2) (encProd encUnary encBits) (encProd encBits encBits)
      TK SK →
    ComputableInO (fun x => evalE x.1 x.2) encBitEncryptionSeed encBits TE SE →
    ComputableInO (fun x => evalCh x.1 x.2) encChooseCoinsInput
      (Encryption.encChoiceOut encBool) TC SC →
    ComputableInO (fun x => evalGu x.1 x.2) (encProd (encKeyedInput encBits) encBits)
      encBool TG SG →
    (∀ world (a : ModLeveledAllocatedTape i D C qK qE qCh qGu),
      ∀ call ∈ replayCalls evalK evalE evalCh world (ModLeveledAllocatedTape.toReplay a),
      GameCall.outputBound evalK evalE evalCh (K a.n) (C a.n) (L a.n) (V a.n) call) →
    (∀ world (a : ModLeveledAllocatedTape i D C qK qE qCh qGu),
      ∀ call ∈ replayCalls evalK evalE evalCh world (prepare (m a.n) (qCh a.n) (qGu a.n), a.tape),
      GameCall.charge TK TE TC TG call ≤
        GameCall.ceiling (tK a.n) (tE a.n) (tCh a.n) (tGu a.n) call ∧
      GameCall.charge SK SE SC SG call ≤
        GameCall.ceiling (sK a.n) (sE a.n) (sCh a.n) (sGu a.n) call) →
    (∀ call, GameCall.samplerLaw E adv evalK evalE evalCh evalGu qK qE qCh qGu call) →
    ∃ (cp kp : ℕ) (P : Type) (_ : Finite P) (preparer : MultiTapeTM kp Bool P),
      (∀ n, preparer.ComputesInTimeAndSpace (encUnary n)
        (encModLeveledSamplerInput (sampleInput i D C qK qE qCh qGu n))
        (cp * (tp n + 1)) (cp * (sp n + 1))) ∧
      ∀ world, ∃ (cr kr : ℕ) (R : Type) (_ : Finite R) (replay : MultiTapeTM kr Bool R), ∀ n,
      let data := sampleInput i D C qK qE qCh qGu n
      let width := (delimit (encModLeveledGameParameters data.1)).length + data.2
      let replayTime := allocatedCost F true (m n) (qCh n) (qGu n) (K n) (L n) (V n)
        (tK n) (tE n) (tCh n) (tGu n)
      let replaySpace := allocatedCost F false (m n) (qCh n) (qGu n) (K n) (L n) (V n)
        (sK n) (sE n) (sCh n) (sGu n)
      let time := 2 * (cp * (tp n + 1)) + 4 + 2 * (width + 1) + 4 + cr * (replayTime + 1)
      let replayCells := (kr + 2) * (2 * max (cr * (replaySpace + 1)) (width + 2) + 1)
      let machine := sampleAndReplay preparer replay
      (∀ final ∈ (ProbComp.eval
        (machine.runClosedConfigFrom time (machine.initialConfig (encUnary n)))).support,
        final.tapes.state = none) ∧
      ProbComp.eval (machine.runClosed time (encUnary n)) =
        (ProbComp.eval (Encryption.game E.keyGen E.encrypt (modLeveledAdversary E i D C adv)
          world n)).map encBool ∧
      machine.toNTM.RunsInSpace (encUnary n)
        ((kr + 2 + kp + 2) * (2 * max (max (cp * (sp n + 1)) replayCells) (width + 2) + 1)) := by
  obtain ⟨F, hF, replayBound⟩ := exists_modLeveledGame_replay_bound
  refine ⟨F, hF, ?_⟩
  intro E adv evalK evalE evalCh evalGu i D C qK qE qCh qGu K L V TK SK TE SE TC SC TG SG
    tK sK tE sE tCh sCh tGu sGu tp sp m prep key encrypt choose guess outputs clocks sampler
  have hr := replayBound evalK evalE evalCh evalGu i D C qK qE qCh qGu K L V
    TK SK TE SE TC SC TG SG tK sK tE sE tCh sCh tGu sGu key encrypt choose guess
    outputs clocks
  apply exists_paid_of_run prep hr
  intro world n
  have keyLaw := sampler (.key (n, []))
  have keySize := key_bounds_of_outputs evalK (outputs false) n
  apply eval_game_eq_map_of_sampler_laws E adv evalK evalE evalCh evalGu i D C qK qE qCh qGu
    world n keyLaw _ (fun pk b => sampler (.encrypt ((n, pk, b), [])))
    (fun artifact => sampler (.choose ((n, encPublicKey artifact), [])))
    (fun state ct => sampler (.guess ((n, state, ct), [])))
  intro k hk
  rw [show ProbComp.eval (E.keyGen n) = _ from keyLaw] at hk
  obtain ⟨seed, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hk
  exact (keySize seed (BitString.mem_support_uniformList_iff.mp hs)).2

end Cslib.Crypto.Homomorphic.Leveled
