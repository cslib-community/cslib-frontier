/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Operators
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Classes.ZPP

/-!
# Logarithmic space with rereadable random bits

This module provides definitions only.

`BPDotL` and `ZPDotL` give a deterministic logspace machine the instance and a uniformly
sampled polynomial-length random string as one read-only input. The random bits can be
reread. `ZPDotL` reuses `Cslib.Complexity.DecidesWithZeroError`, allowing abstention with
probability at most one half while guaranteeing that every definitive answer is correct.

## References

* [Complexity Zoo, BP·L](https://complexityzoo.net/Complexity_Zoo:B#bpdotl)
* [Complexity Zoo, ZP·L](https://complexityzoo.net/Complexity_Zoo:Z)
* [J. Kinne, D. van Melkebeek and R. Shaltiel, *Pseudorandom Generators, Typically-Correct
  Derandomization, and Circuit Lower Bounds*, §3.2.3 and Theorem 4]
  (https://cs.indstate.edu/~jkinne/research/KvMS.pdf)
* N. Nisan, *On read-once vs. multiple access to randomness in logspace*,
  *Theoretical Computer Science* 107 (1993), §1, pp. 135–136
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

variable {α : Type}

/-- Bounded-error logarithmic space with a polynomial-length rereadable random input. -/
def BPDotL (enc : α ↪ List Bool) : Set (Set α) :=
  BPOp enc (L (encPair enc encBits))

/-- Zero-error logarithmic space with a polynomial-length rereadable random input.
On every supported random string the machine gives a correct answer or abstains, and at least
half of the random strings give a definitive answer (`DecidesWithZeroError`). -/
def ZPDotL (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (p : Polynomial ℕ) (V : α × List Bool → Option Bool),
    ComputableInLogSpace V (encPair enc encBits) (encOption encBool) ∧
      DecidesWithZeroError enc p V A}

end Cslib.Complexity
