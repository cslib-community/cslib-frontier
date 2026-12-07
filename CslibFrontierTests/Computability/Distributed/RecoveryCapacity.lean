/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Distributed.ByzantineQuorum.RecoveryCapacity

/-!
# Recovery capacity boundary witnesses

An ordinary module client checks distinct signer counting across empty and repeated epochs,
Byzantine equivocation without recovery, the initial incarnation's extra vote, and the difference
between spreading three recoveries across three correct identities and concentrating them on one.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Distributed.RecoveryCapacity

open Cslib.Distributed.ByzantineQuorum Finset

private def spreadHistory : Fin 4 → RecoveryHistory (Fin 3)
  | 0 => ⟨{0, 1, 2}, []⟩
  | 1 => ⟨{0}, [{1}]⟩
  | 2 => ⟨{1}, [{2}]⟩
  | 3 => ⟨{2}, [{0}]⟩

-- Byzantine identity 0 signs all three values in one incarnation. Each correct identity
-- recovers exactly once, and all three values have three distinct signers.
example :
    (∀ p : Fin 4, p ∉ ({0} : Finset (Fin 4)) →
      (spreadHistory p).IncarnationClean ∧ (spreadHistory p).recoveredVotes.length = 1) ∧
    (spreadHistory 0).recoveredVotes.length = 0 ∧
    (∀ v : Fin 3, (certificateSigners spreadHistory v).card = 3) := by
  unfold RecoveryHistory.IncarnationClean certificateSigners RecoveryHistory.signedValues
  decide

-- The same total budget, concentrated on identity 1, cannot form three certificates.
example : ¬ ∃ h : Fin 4 → RecoveryHistory (Fin 3),
    (∀ p ∉ ({0} : Finset (Fin 4)),
      (h p).IncarnationClean ∧ (h p).recoveredVotes.length ≤ if p = 1 then 3 else 0) ∧
    ∀ v, 3 ≤ (certificateSigners h v).card := by
  rw [exists_certified_histories_iff]
  decide

-- Empty epochs and repeated votes do not create additional distinct signer-value incidences.
example :
    (⟨{0}, [∅, {0}]⟩ : RecoveryHistory (Fin 2)).IncarnationClean ∧
    (⟨{0}, [∅, {0}]⟩ : RecoveryHistory (Fin 2)).signedValues = {0} ∧
    ¬ (⟨{0, 1}, []⟩ : RecoveryHistory (Fin 2)).IncarnationClean := by
  unfold RecoveryHistory.IncarnationClean RecoveryHistory.signedValues
  decide

end CslibFrontierTests.Distributed.RecoveryCapacity
