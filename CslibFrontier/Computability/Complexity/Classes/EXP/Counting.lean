/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.ModP.Time

/-!
# Accepting branch counts in exponential time

This module provides definitions only.

Both classes reuse the all-branches exponential-clock counting interfaces `SharpTIME` and
`ParityTIME`, with transition occurrences distinguished as in the machine characterization of `#P`.

## Main definitions

* `FewEXP`: existential acceptance with an independent exponential bound on ambiguity.
* `ParityEXP`: acceptance by the parity of the accepting branch count.
-/

public section

namespace Cslib.Complexity

variable {α : Type}

/-- FewEXP is the total language class of nondeterministic exponential time with at most
exponentially many accepting paths on every input. The ambiguity exponent is independent of the
clock exponent. This matches the total "FewEXP machine" convention of Allender–Koucký–Ronneburger–
Roy (CCC 2003, Definition 16 and following remark), rather than the promise-instance variant in
[Ronneburger2004], Definition 4.5. -/
@[expose] def FewEXP (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (k : ℕ) (f : α → ℕ), f ∈ SharpTIME enc (fun n => 2 ^ n ^ k) ∧
    ∃ (c d e : ℕ), ∀ a,
      f a ≤ d * 2 ^ (enc a).length ^ c + e ∧ (a ∈ A ↔ 0 < f a)}

/-- Parity EXP is the exponential-time analogue of `ParityP`: accept exactly when the count
of accepting branches is odd. -/
@[expose] def ParityEXP (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ c, ParityTIME enc fun n => 2 ^ n ^ c

end Cslib.Complexity
