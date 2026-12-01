/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.BPP

/-!
# Existential projection of `BPP`

This module provides definitions only.

`Cslib.Complexity.ExistsBPP` applies the polynomially bounded existential operator to a full
`BPP` language on instance/certificate pairs: the underlying `BPP` decider satisfies the
bounded-error gap on every pair, not only on valid certificates (distinguishing `∃·BPP` from the
promise on Merlin certificates in `MA`).

## Main definitions

* `Cslib.Complexity.ExistsBPP`: polynomially bounded existential projection of `BPP`.
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

variable {α : Type}

/-- The existential operator applied to `BPP`. An input belongs to the language exactly when
some polynomial-length certificate makes the pair belong to a `BPP` language. -/
def ExistsBPP (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (p : Polynomial ℕ) (B : Set (α × List Bool)), B ∈ BPP (encPair enc encBits) ∧
    ∀ a, a ∈ A ↔ ∃ w : List Bool, w.length ≤ p.eval (enc a).length ∧ (a, w) ∈ B}

end Cslib.Complexity
