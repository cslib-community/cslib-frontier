/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.Boolean.KtTournament.KwProtocol

/-!
# Client Tests for `KwProtocol`
-/

namespace CslibFrontierTests.Computability.Circuit.Boolean.KtTournament.KwProtocol

open Cslib.Circuits.Boolean.KtTournament

/-- Unsimplified circuit `¬(x₀ ∨ false)` testing negative-polarity constant synthesis and
`kwToCircuit` round-trip. -/
example :
    let negConstCircuit : NotCircuit 1 4 :=
      { gates := fun k =>
          match k.val, k.isLt with
          | 0, _ => .input ⟨0, by decide⟩
          | 1, _ => .const false
          | 2, _ => .or ⟨0, by decide⟩ ⟨1, by decide⟩
          | 3, _ => .not ⟨2, by decide⟩
        outputs := [⟨3, by decide⟩] }
    let negConstProtocol : ConsistentKwProtocol 1 negConstCircuit.notCount 4 (fun x => !x 0) :=
      circuitToKw negConstCircuit ⟨3, by decide⟩ (fun x => !x 0) (fun x => by
        rw [NotCircuit.evalWire_eq_match]
        change (!negConstCircuit.evalWire x ⟨2, by decide⟩) = !x 0
        rw [NotCircuit.evalWire_eq_match]
        change (!(negConstCircuit.evalWire x ⟨0, by decide⟩ ||
          negConstCircuit.evalWire x ⟨1, by decide⟩)) = !x 0
        rw [NotCircuit.evalWire_eq_match, NotCircuit.evalWire_eq_match]
        change (!(x ⟨0, by decide⟩ || false)) = !x 0
        rw [Bool.or_false]
        rfl)
    (kwToCircuit negConstProtocol).evalWire (fun _ => true) negConstProtocol.dag.root = false ∧
    (kwToCircuit negConstProtocol).evalWire (fun _ => false) negConstProtocol.dag.root = true ∧
    (∀ x, (kwToCircuit negConstProtocol).evalWire x negConstProtocol.dag.root = !x 0) := by
  intro negConstCircuit negConstProtocol
  refine ⟨?_, ?_, kwToCircuit_computes negConstProtocol⟩
  · simpa using kwToCircuit_computes negConstProtocol (fun _ => true)
  · simpa using kwToCircuit_computes negConstProtocol (fun _ => false)

end CslibFrontierTests.Computability.Circuit.Boolean.KtTournament.KwProtocol
