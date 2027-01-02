/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Framed list lookup at a binary index with a computed fallback

Combines `Turing.MultiTapeTM.ComputableInPolyTime.listGetD_dyn` and
`Turing.MultiTapeTM.ComputableInPolyTime.binary_min_unary'` to look up an element in a computed
framed list `encList encA` at a binary index `encNat` with a computed fallback `encA`. It sits
beside the list API as a leaf module so that only its clients import it.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.listGetD_binary_dyn`: uniform polynomial-time
  certificate for `(l x).getD (i x) (d x)` with binary index `i` and computed fallback `d`.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Look up an element of a computed framed list at a binary index with a computed fallback in
uniform polynomial time. The index is capped at the list length in unary before lookup, so an
out-of-range binary index costs only its encoded length. -/
theorem listGetD_binary_dyn {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {l : γ → List α} {i : γ → ℕ} {d : γ → α}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hi : ComputableInPolyTime i encIn encNat)
    (hd : ComputableInPolyTime d encIn encA) :
    ComputableInPolyTime (fun x => (l x).getD (i x) (d x)) encIn encA :=
  (listGetD_dyn hl (binary_min_unary' ((length encA).comp hl) hi) hd).of_enc_eq fun x =>
    congrArg encA (by
      simp only [List.getD_eq_getElem?_getD, min_def]
      split_ifs with h
      · simp [List.getElem?_eq_none h]
      · rfl)

end Turing.MultiTapeTM.ComputableInPolyTime
