/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.QueryCount

/-!
# Power-of-two draws in probabilistic programs

`IsDyadicDraw` restricts one draw to a power-of-two range. `AreDyadicDraws` checks every
private draw on every path of a program, irrespective of the answers to external queries.
-/

public section

namespace Cslib.Probability

/-- A private query with index `n` draws from `Fin (n + 1)`. Its size must be a power of two. -/
@[expose] def IsDyadicDraw (n : ℕ) : Prop := ∃ b : ℕ, n + 1 = 2 ^ b

/-- Every private draw is dyadic. External calls are unrestricted by this predicate. -/
@[expose] def AreDyadicDraws {ι : Type*} {S : ι → Type} {α : Type}
    (program : ProbOracleComp S α) : Prop :=
  OracleComp.QueriesSatisfy (Sum.elim IsDyadicDraw (fun _ => True)) program

end Cslib.Probability
