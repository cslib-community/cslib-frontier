/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.Runtime
public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.AllocatedMachine

/-! # Finite machines for the modular leveled game at its component clocks

The same finite preparer writes the allocated metadata and unary coin budget for both
challenge worlds. In each world a fixed finite replay table follows the fair-coin sampler.
The support halts at the stated time and the nondeterministic workspace bound covers every
prefix, including preparation, sampling and both buffered handoffs.
-/

public section

namespace Cslib.Crypto.Homomorphic.Leveled

open Probability Turing Turing.MultiTapeTM Turing.MultiTapePTM ModLeveledGameParameters

/-- Uniform paid machine realization of the original modular game. One primitive polynomial
works before choosing the evaluators, either world or the security parameter. The fixed
preparer and replay constants multiply their respective native bounds. Encryption multiplicity
appears in the time clock, while the workspace clock takes the peak component workspace. -/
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
    ComputableInO (fun x => evalCh x.1 x.2) (encProd (encProd encUnary encBits) encBits)
      (Encryption.encChoiceOut encBool) TC SC →
    ComputableInO (fun x => evalGu x.1 x.2) (encProd (encKeyedInput encBits) encBits)
      encBool TG SG →
    (∀ n, ProbComp.eval (E.keyGen n) = (BitString.uniformList (qK n)).map (evalK n)) →
    (∀ n (seed : List Bool), seed.length = qK n →
      TK (n, seed) ≤ tK n ∧ SK (n, seed) ≤ sK n) →
    (∀ n (pk : List Bool), pk.length ≤ K n → ∀ b,
      ∀ ct ∈ (ProbComp.eval (E.encrypt n pk b)).support, ct.length ≤ L n) →
    (∀ n, ModLeveledGuessInput.ComponentBounds E adv (m n) (K n) (qCh n) (qGu n)
      (min (V n) (qCh n)) (tCh n) (tE n) (tGu n) evalCh evalE TC TE TG) →
    (∀ n, ModLeveledGuessInput.ComponentBounds E adv (m n) (K n) (qCh n) (qGu n)
      (min (V n) (qCh n)) (sCh n) (sE n) (sGu n) evalCh evalE SC SE SG) →
    (∀ n (state ct : List Bool), state.length ≤ qCh n → ct.length ≤ qE n + 1 →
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
  obtain ⟨F, hF, replayBound⟩ := exists_modLeveledGame_replay_bound
  refine ⟨F, hF, ?_⟩
  intro E adv evalK evalE evalCh evalGu i D C qK qE qCh qGu K L V TK SK TE SE TC SC TG SG
    tK sK tE sE tCh sCh tGu sGu tp sp m prep key encrypt choose guess keyLaw keyClock ctSize
    timeBounds spaceBounds guessLaw
  obtain ⟨cp, ⟨kp, P, hP, preparer, hprep⟩, _⟩ := prep
  refine ⟨cp, kp, P, hP, preparer, hprep, ?_⟩
  intro world
  have hr := replayBound E adv evalK evalE evalCh evalGu i D C qK qE qCh qGu K L V
    TK SK TE SE TC SC TG SG tK sK tE sE tCh sCh tGu sGu key encrypt choose guess
    keyLaw keyClock ctSize timeBounds spaceBounds world
  obtain ⟨cr, kr, R, hR, replay, run⟩ := exists_modLeveledGameMachine_of_allocated
    (E := E) (adversary := adv)
    (T := fun n => allocatedCost F true (m n) (qCh n) (qGu n) (K n) (L n) (V n)
      (tK n) (tE n) (tCh n) (tGu n))
    (S := fun n => allocatedCost F false (m n) (qCh n) (qGu n) (K n) (L n) (V n)
      (sK n) (sE n) (sCh n) (sGu n)) preparer world hr
  refine ⟨cr, kr, R, hR, replay, ?_⟩
  intro n
  have h := timeBounds n
  apply run n (K n) _ _ (hprep n) (keyLaw n) h.keys h.encrypt _ (guessLaw n)
  intro artifact ha
  have hc := h.choose artifact ha
  exact ⟨hc.1, fun chosen hs => (hc.2 chosen hs).trans (Nat.min_le_right _ _)⟩

end Cslib.Crypto.Homomorphic.Leveled
