/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.Machine

/-!
# Native modular game clocks on exactly allocated tapes

The fair-coin sampler fixes the tape length from the security parameter. Its replay machine
reads framed game metadata and the sampled bits. A clock proved on this set of inputs therefore
bounds the sampled game on every random branch.
-/

public section

namespace Cslib.Crypto.Homomorphic.Leveled

open Probability Turing Turing.MultiTapeTM Turing.MultiTapePTM

/-- The input to a modular game replay sampled with the parameter's exact coin budget. -/
structure ModLeveledAllocatedTape (i D C qK qE qCh qGu : ℕ → ℕ) where
  /-- Security parameter of the prepared game. -/
  n : ℕ
  /-- Raw tape delivered by the fair-coin sampler. -/
  tape : List Bool
  /-- Every sample has the full allocated length. -/
  length_eq : tape.length = (ModLeveledGameParameters.sampleInput i D C qK qE qCh qGu n).2

/-- Forget the length certificate to obtain exactly the metadata and raw tape expected by
the original deterministic replay. -/
@[expose] def ModLeveledAllocatedTape.toReplay {i D C qK qE qCh qGu : ℕ → ℕ} :
    ModLeveledAllocatedTape i D C qK qE qCh qGu ↪ ModLeveledGameParameters × List Bool :=
  ⟨fun a => ((ModLeveledGameParameters.sampleInput i D C qK qE qCh qGu a.n).1, a.tape), by
    rintro ⟨n, w, hw⟩ ⟨n', w', hw'⟩ h
    obtain rfl : n = n' :=
      congrArg (fun p : ModLeveledGameParameters × List Bool => p.1.primitive.n) h
    obtain rfl : w = w' := congrArg Prod.snd h
    rfl⟩

/-- The sampler's framed metadata followed by the unmodified coin bits. The security parameter
is recoverable from the primitive parameters in the frame. -/
@[expose] def encModLeveledAllocatedTape (i D C qK qE qCh qGu : ℕ → ℕ) :
    ModLeveledAllocatedTape i D C qK qE qCh qGu ↪ List Bool :=
  ModLeveledAllocatedTape.toReplay.trans encModLeveledReplay

variable {E : Scheme} {adversary : Encryption.Adversary}
  {evalK : ℕ → List Bool → List Bool × List Bool}
  {evalE : (ℕ × List Bool × Bool) → List Bool → List Bool}
  {evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool}
  {evalGu : (ℕ × List Bool × List Bool) → List Bool → Bool}
  {i D C qK qE qCh qGu : ℕ → ℕ}

/-- A replay certificate on exactly allocated inputs supplies one finite replay table for every
security parameter. The native machine pays the preparer's actual clocks, both buffered
handoffs and the replay time and workspace at that parameter. The component laws identify its
output distribution with the original encryption game in the chosen world. -/
theorem exists_modLeveledGameMachine_of_allocated {kp : ℕ} {P : Type}
    (preparer : MultiTapeTM kp Bool P) (world : Bool) {T S : ℕ → ℕ}
    (hr : ComputableInO (fun a : ModLeveledAllocatedTape i D C qK qE qCh qGu =>
        modLeveledGameCoins evalK evalE evalCh evalGu i D C qK qE qCh qGu world a.n a.tape)
      (encModLeveledAllocatedTape i D C qK qE qCh qGu) encBool (fun a => T a.n) (fun a => S a.n)) :
    ∃ (c kr : ℕ) (R : Type) (_ : Finite R) (replay : MultiTapeTM kr Bool R),
      ∀ (n pkBound tp sp : ℕ) {ctBound stateBound : ℕ},
      preparer.ComputesInTimeAndSpace (encUnary n)
        (encModLeveledSamplerInput (ModLeveledGameParameters.sampleInput i D C qK qE qCh qGu n))
        tp sp →
      ProbComp.eval (E.keyGen n) = (BitString.uniformList (qK n)).map (evalK n) →
      (∀ key ∈ (ProbComp.eval (E.keyGen n)).support,
        key.1.length ≤ pkBound ∧ key.2.length ≤ C n) →
      (∀ pk, pk.length ≤ pkBound → ∀ message,
        ProbComp.eval (E.encrypt n pk message) =
          (BitString.uniformList (qE n)).map (evalE (n, pk, message)) ∧
        ∀ ciphertext ∈ (ProbComp.eval (E.encrypt n pk message)).support,
          ciphertext.length ≤ ctBound) →
      (∀ artifact, (encPublicKey artifact).length ≤
          publicKeyLengthBound (D n) (C n) pkBound ctBound →
        ProbComp.eval (adversary.choose n (encPublicKey artifact)) =
          (BitString.uniformList (qCh n)).map (evalCh (n, encPublicKey artifact)) ∧
        ∀ chosen ∈ (ProbComp.eval (adversary.choose n (encPublicKey artifact))).support,
          chosen.state.length ≤ stateBound) →
      (∀ state ciphertext, state.length ≤ stateBound → ciphertext.length ≤ ctBound + 1 →
        ProbComp.eval (adversary.guess n state ciphertext) =
          (BitString.uniformList (qGu n)).map (evalGu (n, state, ciphertext))) →
      let data := ModLeveledGameParameters.sampleInput i D C qK qE qCh qGu n
      let width := (delimit (encModLeveledGameParameters data.1)).length + data.2
      let time := 2 * tp + 4 + 2 * (width + 1) + 4 + c * (T n + 1)
      let replaySpace := (kr + 2) * (2 * max (c * (S n + 1)) (width + 2) + 1)
      let machine := sampleAndReplay preparer replay
      (∀ final ∈ (ProbComp.eval
        (machine.runClosedConfigFrom time (machine.initialConfig (encUnary n)))).support,
        final.tapes.state = none) ∧
      ProbComp.eval (machine.runClosed time (encUnary n)) =
        (ProbComp.eval (Encryption.game E.keyGen E.encrypt
          (modLeveledAdversary E i D C adversary) world n)).map encBool ∧
      machine.toNTM.RunsInSpace (encUnary n)
        ((kr + 2 + kp + 2) * (2 * max (max sp replaySpace) (width + 2) + 1)) := by
  obtain ⟨c, ⟨kr, R, hR, replay, hrun⟩, _⟩ := hr
  refine ⟨c, kr, R, hR, replay, ?_⟩
  intro n pkBound tp sp ctBound stateBound hp hkey hkeys hencrypt hchoose hguess
  apply modLeveledGameMachine_spec preparer replay world hp _ hkey hkeys hencrypt hchoose hguess
  dsimp only
  intro tape hlength
  exact hrun ⟨n, tape, hlength⟩

end Cslib.Crypto.Homomorphic.Leveled
