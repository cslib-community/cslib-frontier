/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Peter Selinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Space.GeneralizedGeography.Restricted

/-!
# Generalized Geography is `PSPACE`-hard

The reduction of [Sipser, Theorem 8.14][Sipser2013] for the vertex version of Generalized
Geography [Lichtenstein and Sipser][LichtensteinSipser1980], which adapts Schaefer's reduction from
quantified formulas to geography games [Schaefer1978], starts from true quantified Boolean formulas
in alternating prenex conjunctive normal form (`Cslib.Complexity.TQBFCNF`)
`∃ x₀, ∀ x₁, ⋯, ∃ x_{n-2}, ∀ x_{n-1}, ψ`. Its graph has a diamond for each quantifier, in which the
player of the quantifier chooses a value, then a node from which the second player picks a clause,
from which the first player picks a literal, and the first player wins exactly when the formula is
true.

The reduction here (`Cslib.Complexity.GeneralizedGeography.reduce`) is the reduction to restricted
instances for the first player (`Cslib.Complexity.RestrictedGeography.reduce`), whose graph refines
that construction: each value node becomes a spine of forced moves, and the chooser and clause
nodes become chains of binary choices, so that the graph is bipartite with small degrees. Its
correctness and polynomial time are those of the restricted reduction.

## Main definitions

* `Cslib.Complexity.GeneralizedGeography.reduce`: the reduction from `TQBFCNF`.

## Main results

* `Cslib.Complexity.GeneralizedGeography.reduce_mem_iff`,
  `Cslib.Complexity.GeneralizedGeography.computableInPolyTime_reduce`: the reduction is
  correct and polynomial-time.
* `Cslib.Complexity.polyTimeReducible_TQBFCNF_GeneralizedGeography`,
  `Cslib.Complexity.GeneralizedGeography_pspaceHard`: Generalized Geography is `PSPACE`-hard.

## References

* [M. Sipser, *Introduction to the Theory of Computation*, Theorem 8.14][Sipser2013]
* [D. Lichtenstein, M. Sipser, *GO is polynomial-space hard*][LichtensteinSipser1980]
* [T. J. Schaefer, *On the complexity of some two-person perfect-information games*][Schaefer1978]
-/

public section

namespace Cslib.Complexity

namespace GeneralizedGeography

open Turing.MultiTapeTM

/-- **The reduction from `TQBFCNF`**: the restricted instance of the formula for the first player
(`Cslib.Complexity.RestrictedGeography.reduce`). -/
def reduce (x : PrenexCNF) : GeneralizedGeographyInstance :=
  RestrictedGeography.reduce false x

/-- **The reduction is correct**: the first player wins on the graph of an instance exactly when
its formula is a true closed formula. -/
theorem reduce_mem_iff (x : PrenexCNF) :
    reduce x ∈ GeneralizedGeography ↔ x ∈ TQBFCNF := by
  simpa [reduce] using (RestrictedGeography.reduce_mem_iff false x).1

/-- **The reduction is polynomial-time.** -/
theorem computableInPolyTime_reduce :
    ComputableInPolyTime reduce encPrenexCNF encGeneralizedGeography :=
  RestrictedGeography.computableInPolyTime_reduce false

end GeneralizedGeography

open GeneralizedGeography

/-- **`TQBFCNF` reduces to Generalized Geography** [Sipser, Theorem 8.14][Sipser2013]
[LichtensteinSipser1980]. -/
theorem polyTimeReducible_TQBFCNF_GeneralizedGeography :
    PolyTimeReducible encPrenexCNF encGeneralizedGeography TQBFCNF GeneralizedGeography :=
  ⟨reduce, computableInPolyTime_reduce, fun x => (reduce_mem_iff x).symm⟩

/-- **Generalized Geography is `PSPACE`-hard** [Sipser, Theorem 8.14][Sipser2013]
[LichtensteinSipser1980]. -/
theorem GeneralizedGeography_pspaceHard :
    PSPACEHard encGeneralizedGeography GeneralizedGeography :=
  TQBFCNF_pspaceHard.trans polyTimeReducible_TQBFCNF_GeneralizedGeography

end Cslib.Complexity
