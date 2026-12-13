/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Unification.Hardness
public import CslibFrontier.Computability.Complexity.Problems.Unification.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# P-completeness of explicit finite first-order unifiability

The input consists of two terms in prefix order, with each symbol numbered
in binary. A polynomial-time decider checks for a finite unifier without
expanding the substitution.

## Main results

* `computableInPolyTime_symbolTag` supplies the parser's time hypothesis
  for the fixed numbering.
* `logSpaceComplete` combines polynomial-time membership with the logspace
  reduction from false monotone circuit value for one binary constructor and two constants.

## References

* [DworkKanellakisMitchell1984], §4, Theorem 2, states completeness for
  simple DAGs. Here the inputs are explicit finite terms, the representation
  discussed alongside simple DAGs on p. 38.
-/

public section

open Turing.MultiTapeTM

namespace Cslib.Complexity.Unification

/-- The fixed numbering supports polynomial-time tag and arity queries.
The pair constructor has code 0, the constants have codes 1 and 2, and every larger
number denotes a variable. -/
@[fun_prop]
theorem computableInPolyTime_symbolTag :
    ComputableInPolyTime symbolTag (encSymbol symbolCode) encNat := by
  have h : ComputableInPolyTime (fun n : ℕ => if n = 0 then 3 else if n ≤ 2 then 1 else 0)
      encNat encNat := by fun_prop
  have hc : ComputableInPolyTime symbolCode (encSymbol symbolCode) encNat :=
    .of_eq fun _ => rfl
  refine (h.comp hc).of_enc_eq ?_
  rintro (x | ⟨n, f⟩)
  · simp [symbolTag, symbolCode]
  · cases f <;> rfl

/-- Deciding whether two explicit finite terms unify is P-complete under
deterministic logspace many-one reductions, even over one binary constructor
and two constants. Variables are natural numbers written in binary. -/
theorem logSpaceComplete :
    LogSpaceComplete @P (encUnificationInstance language ℕ symbolCode) (Unifiable language ℕ) :=
  ⟨mem_P computableInPolyTime_symbolTag, logSpaceHard⟩

end Cslib.Complexity.Unification
