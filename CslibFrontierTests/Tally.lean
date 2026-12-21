/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Padding.Tally
import CslibFrontier.Computability.Complexity.Classes.Tally
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-! Concrete tally-language, residue/fingerprint, conjunctive-reduction, and tally-padding tests. -/

set_option linter.privateModule false

namespace CslibFrontierTests.Tally

open Cslib.Complexity Turing.MultiTapeTM

example : encUnary '' {0, 3} ∈ TALLY ∧ encUnary '' {0, 3} ∈ SPARSE encBits ∧
    ({[true, false]} : Set (List Bool)) ∉ TALLY :=
  ⟨image_encUnary_mem_TALLY _, TALLY_subset_SPARSE (image_encUnary_mem_TALLY _),
    fun h => by simpa using h [true, false] rfl false (by simp)⟩

example : Tally.residue 2 [true, false, true] = 2 ∧ Tally.residue 3 [true, false, true] = 1 ∧
    Tally.residue 2 [true, false, true] = Cslib.BitString.binaryValue [true, false, true] % 3 ∧
    Tally.fingerprint [true, false] 0 = Tally.fingerprint [true, true] 0 ∧
    Tally.fingerprint [true, false] 1 ≠ Tally.fingerprint [true, true] 1 := by decide

example : ∃ m < 9, Tally.fingerprint [true, false] m ∉ Tally.fingerprints {[true, true]} :=
  Tally.exists_fingerprint_notMem (s := 1)
    (fun T hT => Finset.card_le_one.2 fun a ha b hb => by rw [(hT a ha).1, (hT b hb).1])
    (by decide) (by simp)

example (A : Set ℕ) :
    (∃ T ∈ TALLY,
      PolyTimeCTTReducible encBits encBits ({[true, false], [false]} : Set (List Bool)) T) ∧
    PolyTimeCTTReducible encBits encUnary {w : List Bool | ∀ n ∈ List.range w.length, n ∈ A} A :=
  ⟨exists_mem_TALLY_polyTimeCTTReducible_of_mem_SPARSE (Set.toFinite _).mem_SPARSE,
    (PolyTimeCTTReducible.refl encUnary A).forall_mem (by fun_prop)⟩

example (u : List Bool) (m : ℕ) (hm : 2 ^ u.length ≤ m) :
    tallyDecode (tallyEncode (delimit u ++ List.replicate m true)) =
      delimit u ++ List.replicate m true ∧
    tallyEncode (delimit [false] ++ List.replicate 2 true) = Nat.pair (tallyCode [false]) 2 :=
  ⟨by rw [tallyEncode_delimit_append hm, tallyDecode_pair_tallyCode],
    tallyEncode_delimit_append (by norm_num)⟩

end CslibFrontierTests.Tally
