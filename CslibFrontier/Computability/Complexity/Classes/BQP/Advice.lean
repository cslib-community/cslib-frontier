/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Advice
public import CslibFrontier.Computability.Complexity.Classes.BQP

/-!
# BQP with classical advice

This module provides definitions only.

These are Karp–Lipton advice classes [Karp, Lipton][KarpLipton1980]. The decider receives
a framed advice word followed by the input, with time polynomial in the complete encoded
length. Membership in the decider's language has bounded error on every pair, including
pairs with incorrect advice. Only the advice used to recover the original language needs to
depend on input length alone.

## Main definitions

* `BQPLog`: logarithmic-length advice (`BQPPoly` lives in
  `CslibFrontier.Computability.Circuit.Quantum.NonUniform`).
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- BQP with logarithmic-length Karp–Lipton advice. -/
def BQPLog : Set (Set (List Bool)) :=
  {L | ∃ c : ℕ,
    L ∈ WithAdvice (BQP (encProd encBits encBits)) (fun n => c * (Nat.log2 n + 1))}

end Cslib.Complexity
