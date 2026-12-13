/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Foundations.Data.Nat.InverseAckermann
public import Mathlib.Computability.Primrec.Basic

/-!
# Ackermann time

This module provides definitions only.

`Cslib.Complexity.Ack` is the class of problems decidable in time bounded by the diagonal
fast-growing function (`Nat.ackermann`) applied to a primitive-recursive function of the input
length [Schmitz, Sections 2.2 and 2.3][Schmitz2016].
-/

public section

namespace Cslib.Complexity

/-- Ackermann time uses the limit level `ω` with fundamental sequence `ω[n] = n + 1` of the
fast-growing hierarchy (`Nat.ackermann`), composed with a primitive-recursive bound on the
encoded input length. -/
@[expose] def Ack {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ p : ℕ → ℕ, Nat.Primrec p ∧ A ∈ DTIME enc (fun n => Nat.ackermann (p n + 1) (p n))}

end Cslib.Complexity
