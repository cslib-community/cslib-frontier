/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.Swap
import Mathlib.Data.Fintype.Powerset

/-!
# A graph meeting the hypotheses of Section 3.6 with eight variables

Constraint `c` of `witness8` touches the variables `c - 1`, `c` and `c + 2` modulo `8`. Every set of
at most one constraint has an odd boundary of size other than one, every set of two constraints has
an odd boundary of at least four variables, and the all-true assignment is the only solution of the
parity system (`witness8_allTrue`, `witness8_unique`). So the hypotheses of
[HeckettCostaWaldchen2026, Section 3.6] hold with `r = 1` and the bound `L = 4`, and the consistent
swaps form a Duplicator strategy with four pebbles.

## Main definitions

* `witness8` is the relation of the graph.
* `witness8Strategy` is the strategy for its homogeneous parity formula.

## Main results

* `witness8_h1` and `witness8_h2` verify the two odd boundary conditions.
* `witness8_unique` and `witness8_allTrue` identify the unique solution.

## References

* [HeckettCostaWaldchen2026]
-/

public section

namespace Cslib.GameTheory.Debate.SAT

open Finset Cslib.Logic.PL

/-- The eight-variable circulant graph: constraint `c` touches `c - 1`, `c` and `c + 2`. -/
@[expose] def witness8 (c v : Fin 8) : Prop := v = c - 1 ∨ v = c ∨ v = c + 2

instance (c v : Fin 8) : Decidable (witness8 c v) := by unfold witness8; infer_instance

/-- No set of at most one constraint has an odd boundary of exactly one variable. -/
theorem witness8_h1 : ∀ C : Finset (Fin 8), #C ≤ 1 → #(oddNeighbors witness8 C) ≠ 1 := by
  decide +kernel

/-- Every set of two constraints has an odd boundary of at least four variables. -/
theorem witness8_h2 :
    ∀ C : Finset (Fin 8), 1 < #C → #C ≤ 2 * 1 → 4 ≤ #(oddNeighbors witness8 C) := by
  decide +kernel

/-- The all-true assignment is the only solution of the parity system of `witness8`. -/
theorem witness8_unique (x : Fin 8 → Bool)
    (hx : ∀ c, parityOn ({v | witness8 c v} : Finset (Fin 8)) x = true) : x = fun _ => true := by
  revert x
  decide +kernel

/-- The all-true assignment is a solution of the parity system of `witness8`: every constraint
touches three variables. With `witness8_unique`, exactly one of `x_i` and `¬x_i` is true for every
`i`. -/
theorem witness8_allTrue :
    ∀ c, parityOn ({v | witness8 c v} : Finset (Fin 8)) (fun _ => true) = true := by
  decide +kernel

/-- The consistent swaps of `witness8` form a Duplicator strategy with four pebbles for its
homogeneous parity formula. -/
noncomputable def witness8Strategy : CNF.DuplicatorStrategy (parityCNF witness8 false) 4 :=
  consistentSwapStrategy 1 4 le_rfl witness8_h2

/-- Every one-variable swap is a position of `witness8Strategy`. -/
theorem witness8Strategy_mem_single (i : Fin 8) : witness8Strategy.Mem (fun _ => true) {i} :=
  consistentSwapStrategy_mem_single le_rfl witness8_h2 witness8_h1 (by norm_num) i

end Cslib.GameTheory.Debate.SAT
