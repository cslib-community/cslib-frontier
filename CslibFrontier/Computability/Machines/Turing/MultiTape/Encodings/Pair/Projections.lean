/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (additions to crei/tidy-universal `Encodings/Pair.lean`)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair

/-!
# Projections of the framed pair encoding

`undelimit` and `dropDelimited` recover the two components of an `encProd` word. `simp` already
proves these through `encProd_apply`, `undelimit_delimit_append` and `dropDelimited_delimit_append`.
The named lemmas are for `rw` and for proofs that must not unfold `encProd`.

## Main results

* `Turing.MultiTapeTM.undelimit_encProd`: `undelimit` reads the first component of an `encProd`
  word.
* `Turing.MultiTapeTM.dropDelimited_encProd`: `dropDelimited` reads the second component.
* `Turing.MultiTapeTM.undelimit_encProd_encBits`,
  `Turing.MultiTapeTM.dropDelimited_encProd_encBits`: the same facts for a raw bit-string component,
  with `encBits` already removed.
-/

public section

namespace Turing.MultiTapeTM

universe u v

variable {α : Type u} {β : Type v}

/-- `undelimit` recovers the first component of an `encProd` word. -/
theorem undelimit_encProd (enc₁ : α ↪ List Bool) (enc₂ : β ↪ List Bool) (a : α) (b : β) :
    undelimit (encProd enc₁ enc₂ (a, b)) = enc₁ a :=
  undelimit_delimit_append (enc₁ a) (enc₂ b)

/-- `dropDelimited` recovers the second component of an `encProd` word. -/
theorem dropDelimited_encProd (enc₁ : α ↪ List Bool) (enc₂ : β ↪ List Bool) (a : α) (b : β) :
    dropDelimited (encProd enc₁ enc₂ (a, b)) = enc₂ b :=
  dropDelimited_delimit_append (enc₁ a) (enc₂ b)

/-- `undelimit_encProd` for a raw bit-string first component. -/
theorem undelimit_encProd_encBits {γ : Type*} (enc : γ ↪ List Bool) (a : List Bool) (b : γ) :
    undelimit (encProd encBits enc (a, b)) = a :=
  undelimit_encProd encBits enc a b

/-- `dropDelimited_encProd` for a raw bit-string second component. -/
theorem dropDelimited_encProd_encBits {γ : Type*} (enc : γ ↪ List Bool) (a : γ) (b : List Bool) :
    dropDelimited (encProd enc encBits (a, b)) = b :=
  dropDelimited_encProd enc encBits a b

/-! ### Former names, removed with `encPair` -/

alias undelimit_encPair := undelimit_encProd

alias dropDelimited_encPair := dropDelimited_encProd

alias undelimit_encPair_encBits := undelimit_encProd_encBits

alias dropDelimited_encPair_encBits := dropDelimited_encProd_encBits

end Turing.MultiTapeTM
