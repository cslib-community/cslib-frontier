/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option

/-!
# Encoded sizes when selecting from lists and options

The optional head of a framed list and a value selected from an option have size bounds that
include the option tag and a possible default. These facts do not require a computation certificate.

## Main results

* `Turing.MultiTapeTM.length_encOption_head?_le`: bound the encoded optional head by the encoded
  list.
* `Turing.MultiTapeTM.length_enc_getD_le`: bound an encoded selected value by the option and its
  default.
* `Turing.MultiTapeTM.length_encOption_encBool_le`: an encoded optional Boolean has at most two
  symbols.
* `Turing.MultiTapeTM.list_take_succ_encSilentOption`: taking `cap + 1` bits leaves
  `encSilentOption enc opt` unchanged when every `some` payload fits within `cap` bits.
-/

public section

namespace Turing.MultiTapeTM

variable {β γ : Type} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}

/-- The encoded optional head is bounded by the encoded list plus its option tag. -/
theorem length_encOption_head?_le (l : List β) :
    (encSilentOption encB l.head?).length ≤ (encList encB l).length + 1 := by
  cases l with
  | nil => simp
  | cons b l =>
    have := SizedListEncoding.length_elem_le (encA := encB) (encL := encList encB)
      (b :: l) b List.mem_cons_self
    simp only [List.head?_cons, encSilentOption_some, List.length_cons]
    omega

/-- An encoded optional Boolean has at most two symbols: the tag and the bit. -/
theorem length_encOption_encBool_le (o : Option Bool) : (encSilentOption encBool o).length ≤ 2 := by
  cases o <;> simp

/-- Selecting an option value or its default charges the option and the encoded default. -/
theorem length_enc_getD_le [Inhabited γ] (o : Option γ) :
    (encC (o.getD default)).length ≤ (encSilentOption encC o).length + (encC default).length := by
  cases o with
  | none => simp
  | some c => simp only [Option.getD_some, encSilentOption_some, List.length_cons]; omega

/-- Prefix truncation of `encSilentOption enc opt` at `cap + 1` leaves the encoding unchanged
whenever every `some x` payload has encoded length at most `cap`. -/
theorem list_take_succ_encSilentOption {α : Type*} {enc : α ↪ List Bool} {cap : ℕ}
    {opt : Option α} (hopt : ∀ x, opt = some x → (enc x).length ≤ cap) :
    List.take (cap + 1) (encSilentOption enc opt) = encSilentOption enc opt := by
  refine List.take_of_length_le ?_
  cases opt with
  | none => simp [encSilentOption_none]
  | some x => simpa [encSilentOption_some] using Nat.succ_le_succ (hopt x rfl)

end Turing.MultiTapeTM
