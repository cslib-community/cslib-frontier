/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Protocols.UC.Constructions.ReceiverAnd

/-! # Receiver-output AND execution witnesses -/

namespace Cslib.Crypto.Protocols.UC.ReceiverAnd

private abbrev real (C : Finset (Fin 2)) :=
  corruptRouter C (compose inOT (fot Bool).toProtocol 0 C)

private abbrev port := execSpec 2 (SFEInput Bool) (SFEOutput Bool) NetQ NetR

private def raw (i : Fin 2) (x : OTInput Bool) : ProbOracleComp port NetR :=
  queryAdv (.inr (.inr (.inl (i, x))))

private def schedule (cmd : OTBackdoor) : ProbOracleComp port NetR :=
  queryAdv (.inr (.inr (.inr cmd)))

-- The ideal computes the truth table, and the all-honest OT execution delivers a true result.
example (a b : Bool) :
    let s : SFEState 2 Bool :=
      { inputs := fun i => some (if i = 0 then a else b), delivered := fun i => decide (i = 1) }
    (functionality.onInput 1 .query).run s = pure (some (.output (a && b)), s) := rfl

example :
    (real ∅).run (do
      let _ ← queryParty 0 (.input true)
      let _ ← queryParty 1 (.input true)
      let _ ← schedule .deliver
      queryParty 1 .query) = pure (some (.output true)) := rfl

-- A corrupted sender can set its first entry to one. An honest receiver choosing zero masks it.
example :
    (real {0}).run (do
      let _ ← raw 0 (.send ⟨true, false⟩)
      let _ ← queryParty 1 (.input false)
      let _ ← schedule .deliver
      queryParty 1 .query) = pure (some (.output false)) := rfl

-- The simulator replays the raw first entry when both parties are corrupt.
private def bothCorrupt : ProbOracleComp port NetR := do
  let _ ← raw 0 (.send ⟨true, false⟩)
  let _ ← raw 1 (.choose false)
  let _ ← schedule .deliver
  raw 1 .query

example :
    (real {0, 1}).run bothCorrupt = pure (.inr (.inr (.inl (some (.delivered true))))) ∧
    (execMachine functionality.toProtocol simulator 0 {0, 1}).run bothCorrupt =
      pure (.inr (.inr (.inl (some (.delivered true))))) := ⟨rfl, rfl⟩

-- Replacing the raw table cannot overwrite the simulator's first entry.
example : (((simulator 0 {0, 1}).handle (.inr (.inr (.inl (0, .send ⟨false,true⟩))))).run
    { firstEntry := some true, choice := some false }) =
    (do
      let _ ← queryNet (.inl (0, .input true))
      return (.inr (.inr (.inl none)), { firstEntry := some true, choice := some false })) := rfl

-- Releasing then aborting preserves a previously delivered honest receiver output.
example : (functionality.onBackdoor .abort).run
    { inputs := fun _ => some true, delivered := fun i => decide (i = 1) } =
    pure (.ack, { inputs := fun _ => some true, delivered := fun i => decide (i = 1) }) := rfl

-- Abort before either input is visible only at the receiver, even after a release attempt.
example :
    (real ∅).run (do
      let _ ← schedule .abort
      let _ ← schedule .deliver
      let sender ← queryParty 0 .query
      let receiver ← queryParty 1 .query
      return (sender, receiver)) = pure (none, some .aborted) := rfl

end Cslib.Crypto.Protocols.UC.ReceiverAnd
