/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace.GapL.Basic
public import Mathlib.Data.Nat.Prime.Defs

/-!
# GapL-defined modular and stoic logspace classes

This module provides definitions only.

`VariableModL` and `SPL` define logspace classes in terms of `Cslib.Complexity.GapL`; fixed-modulus
`Mod_k L` (including parity logspace `ModL 2`) lives in
`CslibFrontier.Computability.Complexity.Classes.LogSpace.Modular` as `Cslib.Complexity.ModL`.

## Main definitions

* `Cslib.Complexity.VariableModL`: variable prime-power modulus logspace counting.
* `Cslib.Complexity.SPL`: stoic probabilistic logarithmic space.

## References

* [Complexity Zoo, modular logarithmic space](https://complexityzoo.net/Complexity_Zoo:M#modl)
* [E. Allender and M. Ogihara, *Relationships Among PL, #L, and the
  Determinant*][AllenderOgihara1996]
* [L. Fortnow, *Counting Complexity*][Fortnow1997]
-/

public section

namespace Cslib.Complexity

open _root_.Turing.MultiTapeTM

variable {α : Type}

/-- Variable-modulus logspace counting (called `ModL` in [Vijayaraghavan, Definition 2.6]
(https://eccc.weizmann.ac.il/report/2009/082/download/#page=4); fixed-modulus `Mod_k L` uses the
name `Cslib.Complexity.ModL` in `LogSpace.Modular`). The modulus is the length of a unary string
output in deterministic logarithmic space and must be a positive power of a prime. Membership
uses nonzero residue of a `GapL` function. -/
@[expose] def VariableModL (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ f ∈ GapL enc, ∃ g : α → List Bool, ComputableInLogSpace g enc encBits ∧
    ∀ a, (∃ p e : ℕ, Nat.Prime p ∧ 0 < e ∧ g a = List.replicate (p ^ e) false) ∧
      (a ∈ A ↔ f a % (g a).length ≠ 0)}

/-- Stoic probabilistic logspace, whose indicator is a `GapL` function. -/
@[expose] def SPL (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ f ∈ GapL enc, (∀ a, f a = 0 ∨ f a = 1) ∧ ∀ a, a ∈ A ↔ f a = 1}

end Cslib.Complexity
