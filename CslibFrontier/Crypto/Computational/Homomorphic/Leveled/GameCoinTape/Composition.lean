/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.Parameters
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators

/-!
# Native composition of the modular encryption game

The outer game splits a single tape into a target key, correlated tagged choice, challenge
and guess. Preparing arguments costs linear time and workspace in the metadata and tape.
The component clocks are evaluated on the inputs supplied on this execution.
-/

public section

namespace Cslib.Crypto.Homomorphic.Leveled

open Turing.MultiTapeTM

/-- Framed game metadata followed by the complete raw game tape. -/
abbrev encModLeveledReplay := encProd encModLeveledGameParameters encBits

/-- Framed game metadata and target public key followed by the choice tape. -/
abbrev encModLeveledChoiceReplay := encProd encModLeveledGameParameters (encProd encBits encBits)

/-- Framed metadata, tagged state and challenge followed by the raw guessing tape. -/
abbrev encModLeveledGuessReplay :=
  encProd encModLeveledGameParameters (encProd encBits (encProd encBits encBits))

/-- Replay the padded choice using the original zero-link payload and modular selector. -/
@[expose] def ModLeveledGameParameters.choose
    (p : ModLeveledGameParameters) (evalK : ℕ → List Bool → List Bool × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool)
    (pk tape : List Bool) : (Bool × Bool) × List Bool :=
  let m := p.primitive
  modLeveledChooseCoins evalK (fun input seed =>
    zeroLinkChooseCoins evalK evalE evalCh input.1 m.depth m.capacity m.keyCoins m.encCoins
      input.2 seed) m.n m.indexCoins m.depth m.capacity m.keyCoins pk tape

/-- Replay the original tagged guess with the prepared component allocations. -/
@[expose] def ModLeveledGameParameters.guess
    (p : ModLeveledGameParameters)
    (evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evalGu : (ℕ × List Bool × List Bool) → List Bool → Bool)
    (state challenge tape : List Bool) : Bool :=
  modLeveledGuessCoins evalCh evalE evalGu p.primitive.n p.primitive.capacity
    p.primitive.encCoins p.chooseCoins p.guessCoins state challenge tape

/-- Native game replay on prepared metadata. All four seed blocks use the original layout. -/
@[expose] def ModLeveledGameParameters.replay
    (p : ModLeveledGameParameters) (evalK : ℕ → List Bool → List Bool × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool)
    (evalGu : (ℕ × List Bool × List Bool) → List Bool → Bool) (world : Bool)
    (tape : List Bool) : Bool :=
  let n := p.primitive.n
  let target := evalK n (tape.take p.primitive.keyCoins)
  let rem := tape.drop p.primitive.keyCoins
  let choice := p.choose evalK evalE evalCh target.1 (rem.take p.choiceBudget)
  let rest := rem.drop p.choiceBudget
  let message :=
    if world then Encryption.ChoiceOut.msg₁ choice else Encryption.ChoiceOut.msg₀ choice
  let challenge := evalE (n, target.1, message) (rest.take p.primitive.encCoins)
  p.guess evalCh evalE evalGu choice.2 challenge (rest.drop p.primitive.encCoins)

/-- Preparing the values for the current security parameter reproduces the exact original
evaluator in either world, even on a short raw tape. -/
theorem ModLeveledGameParameters.replay_prepare
    (evalK : ℕ → List Bool → List Bool × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool)
    (evalGu : (ℕ × List Bool × List Bool) → List Bool → Bool)
    (i D C qK qE qCh qGu : ℕ → ℕ) (world : Bool) (n : ℕ) (tape : List Bool) :
    (ModLeveledGameParameters.prepare ⟨n, i n, D n, C n, qK n, qE n⟩ (qCh n) (qGu n)).replay
      evalK evalE evalCh evalGu world tape =
    modLeveledGameCoins evalK evalE evalCh evalGu i D C qK qE qCh qGu world n tape := by
  rfl

/-- The outer game uses the native clocks at the correlated raw inputs to all four stages.
The two tagged stage certificates supply the costs of the original modular choice and guess. -/
theorem ModLeveledGameParameters.computableInO_replay
    {evalK : ℕ → List Bool → List Bool × List Bool}
    {evalE : (ℕ × List Bool × Bool) → List Bool → List Bool}
    {evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool}
    {evalGu : (ℕ × List Bool × List Bool) → List Bool → Bool}
    {TK SK : ℕ × List Bool → ℕ} {TE SE : (ℕ × List Bool × Bool) × List Bool → ℕ}
    {TC SC : ModLeveledGameParameters × List Bool × List Bool → ℕ}
    {TG SG : ModLeveledGameParameters × List Bool × List Bool × List Bool → ℕ}
    (hk : ComputableInO (fun p => evalK p.1 p.2) (encProd encUnary encBits)
      (encProd encBits encBits) TK SK)
    (he : ComputableInO (fun p => evalE p.1 p.2) (encProd (encKeyedInput encBool) encBits)
      encBits TE SE)
    (hc : ComputableInO (fun p => p.1.choose evalK evalE evalCh p.2.1 p.2.2)
      encModLeveledChoiceReplay (Encryption.encChoiceOut encBool) TC SC)
    (hg : ComputableInO (fun p => p.1.guess evalCh evalE evalGu p.2.1 p.2.2.1 p.2.2.2)
      encModLeveledGuessReplay encBool TG SG) (world : Bool) :
    let keyArg := fun p : ModLeveledGameParameters × List Bool =>
      (p.1.primitive.n, p.2.take p.1.primitive.keyCoins)
    let target := fun p => evalK (keyArg p).1 (keyArg p).2
    let rem := fun p : ModLeveledGameParameters × List Bool => p.2.drop p.1.primitive.keyCoins
    let choiceArg := fun p => (p.1, (target p).1, (rem p).take p.1.choiceBudget)
    let chosen := fun p => p.1.choose evalK evalE evalCh (target p).1
      ((rem p).take p.1.choiceBudget)
    let rest := fun p => (rem p).drop p.1.choiceBudget
    let encArg := fun p => ((p.1.primitive.n, (target p).1,
      if world then Encryption.ChoiceOut.msg₁ (chosen p) else Encryption.ChoiceOut.msg₀ (chosen p)),
      (rest p).take p.1.primitive.encCoins)
    let challenge := fun p => evalE (encArg p).1 (encArg p).2
    let guessArg := fun p => (p.1, (chosen p).2, challenge p, (rest p).drop p.1.primitive.encCoins)
    ComputableInO (fun p => p.1.replay evalK evalE evalCh evalGu world p.2) encModLeveledReplay
      encBool (fun p => (encModLeveledReplay p).length +
        TK (keyArg p) + TC (choiceArg p) + TE (encArg p) + TG (guessArg p))
      (fun p => (encModLeveledReplay p).length +
        SK (keyArg p) + SC (choiceArg p) + SE (encArg p) + SG (guessArg p)) := by
  have hm := ComputableInO.fst encModLeveledGameParameters encBits
  have ht := ComputableInO.snd encModLeveledGameParameters encBits
  have hp := encModLeveledGameParameters_primitive_inO.comp_linear hm
  have hn := encModLeveledPrimitiveParameters_n_inO.comp_linear hp
  have hqk := encModLeveledPrimitiveParameters_keyCoins_inO.comp_linear hp
  have hqe := encModLeveledPrimitiveParameters_encCoins_inO.comp_linear hp
  have hqc := encModLeveledGameParameters_choiceBudget_inO.comp_linear hm
  have htake := ComputableInO.of_linear ComputableInDegree.bitsTake
  have hdrop := ComputableInO.of_linear ComputableInDegree.bitsDrop
  have hkey := hk.comp (hn.prod (htake.comp_linear (ht.prod hqk)))
  have hrem := hdrop.comp_linear (ht.prod hqk)
  have hchoice := hc.comp (hm.prod (hkey.fst'.prod (htake.comp_linear (hrem.prod hqc))))
  have hrest := hdrop.comp_linear (hrem.prod hqc)
  have hselect : ComputableInO (fun choice => if world then Encryption.ChoiceOut.msg₁ choice
      else Encryption.ChoiceOut.msg₀ choice) (Encryption.encChoiceOut encBool) encBool
      (fun choice => (Encryption.encChoiceOut encBool choice).length)
      (fun choice => (Encryption.encChoiceOut encBool choice).length) := by
    have hid := ComputableInO.of_eq (encIn := Encryption.encChoiceOut encBool) (f := id)
      (fun _ => rfl)
    cases world
    · exact hid.fst'.fst'
    · exact hid.fst'.snd'
  have hmsg := hselect.comp_linear hchoice
  have hchallenge := he.comp ((hn.prod (hkey.fst'.prod hmsg)).prod
    (htake.comp_linear (hrest.prod hqe)))
  have hguess := hg.comp (hm.prod (hchoice.snd'.prod
    (hchallenge.prod (hdrop.comp_linear (hrest.prod hqe)))))
  exact hguess.mono 32 (fun p => by dsimp only [Function.comp_apply, encModLeveledReplay]; omega)
    (fun p => by dsimp only [Function.comp_apply, encModLeveledReplay]; omega)

end Cslib.Crypto.Homomorphic.Leveled
