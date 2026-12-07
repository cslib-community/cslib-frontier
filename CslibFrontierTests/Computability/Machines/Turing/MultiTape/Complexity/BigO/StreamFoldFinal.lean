/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal

/-!
# Tests for `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal`

Module-boundary checks for `Turing.MultiTapeTM.ComputableInO.streamFold_pair_final` on finite-state
streaming folds and boundary empty/singleton inputs.
-/

public section

namespace CslibFrontierTests.StreamFoldFinal

open Turing.MultiTapeTM Encodings

/-- Negated XOR fold over a list of Booleans starting from an initial Boolean state. -/
@[expose] def parityNot (p : Bool × List Bool) : Bool :=
  !(p.2.foldl xor p.1)

example : parityNot (false, []) = true := by decide

example : parityNot (true, [true]) = true := by decide

example : parityNot (true, [true, false, true]) = false := by decide

/-- `streamFold_pair_final` yields a linear-time, constant-space `ComputableInO` certificate for
`parityNot`. -/
theorem parityNot_computableInO :
    ∃ D : ℕ, ComputableInO parityNot (encProd encBool (encList encBool)) encBool
      (fun p => (p.2.length + 1) * (1 + 1) ^ D)
      (fun _ => (1 + 1) ^ D) := by
  have hnext : ComputableInPolyTime (fun q : Bool × Bool => xor q.1 q.2)
      (encProd encBool encBool) encBool :=
    ComputableInPolyTime.of_finite _
  have hfinish : ComputableInPolyTime not encBool encBool :=
    ComputableInPolyTime.of_finite _
  exact ComputableInO.streamFold_pair_final (lMax := fun _ => 1) hnext hfinish
    (fun _ _ _ => by simp [encBool_apply])
    (fun _ _ _ => by simp [encBool_apply])

end CslibFrontierTests.StreamFoldFinal
