/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.MAC.EncryptedBirthday

/-! A sixteen-digest instance of the encrypted MAC birthday lower bound. -/

open Cslib Cslib.Crypto
open scoped NNReal

set_option linter.privateModule false

private theorem birthday_lower_fourBitDigest :
    let A := encryptedMACBirthdayForger ⟨Nat.sqrt (2 ^ 4), 4, 4⟩
    A.IsQueryBounded (Nat.sqrt (2 ^ 4) + 1) ∧
      (1 / 8 : ℝ≥0) ≤ Experiment.succProbability
        (forgeExperiment ((fun key : BitString 1 × BitString 1 => ((), key)) <$>
          pure (fun _ => false, fun _ => false))
          (Signer.ofSign (fun _ (_ : Unit × List Bool) => pure (List.replicate 4 false)))
          (fun _ _ _ tag => decide (List.replicate 4 false = tag)) freshMessage
          (fun _ => (fun result : List Bool × List Bool => (((), result.1), result.2)) <$> A)) :=
  succProbability_encryptedMACBirthdayForger (n := 1) (d := 4) (limit := 4)
    (width := fun _ => 4) (cap := fun _ => 3)
    (fun _ _ => List.replicate 4 false) (fun _ y => y) (pure (fun _ => false, fun _ => false))
    (Nat.zero_lt_succ 3) (Nat.le_refl 3) (Nat.le_refl 16) (Nat.le_refl 16)
    (fun _ _ _ => List.length_replicate)
    (by
      unfold PRF.IsBlockExtendableOn
      intros
      rfl)
    (fun _ _ _ _ _ h => h)
    (fun _ _ _ => List.length_replicate.le)

private theorem birthday_queryBudget_fourBitDigest :
    (encryptedMACBirthdayForger ⟨Nat.sqrt (2 ^ 4), 4, 4⟩).IsQueryBounded 5 := by
  have hq : Nat.sqrt (2 ^ 4) = 4 := Nat.sqrt_eq 4
  rw [hq]
  exact encryptedMACBirthdayForger_queryBound ⟨4, 4, 4⟩
