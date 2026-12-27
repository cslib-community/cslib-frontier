/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.Leaves
public import CslibFrontier.Computability.DecisionTree.NormalForm

/-!
# Size of the two normal forms of a decision tree

The sum of the two formula sizes counts reachable paths. Each structural
leaf can contribute at most once, including when a path repeats a query.

## Main results

* `length_toDNF_add_length_toCNF_le` bounds the two sizes together.
* `nodup_of_mem_toCNF` gives the distinct-variable condition for clauses.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Proposition 4.5, p. 94.
-/

public section

namespace Cslib.DecisionTree

open Cslib.Logic.PL

variable {ι : Type*} [DecidableEq ι]

private theorem length_paths_le (t : DecisionTree ι Bool) (p : Term ι) :
    (t.toDNFAux p).length + ((t.map not).toDNFAux p).length ≤ t.leafCount := by
  induction t generalizing p with
  | leaf b => cases b <;> simp [map, toDNFAux, leafCount]
  | node i l r hl hr =>
    simp only [map, toDNFAux, leafCount]
    cases p.lookup i with
    | some b =>
      cases b
      · exact (hl p).trans (Nat.le_add_right _ _)
      · exact (hr p).trans (Nat.le_add_left _ _)
    | none =>
      simp only [List.length_append]
      have := hl ((i, false) :: p)
      have := hr ((i, true) :: p)
      omega

/-- **Proposition 4.5** [O'Donnell][ODonnell2014]. The DNF and CNF computing the
tree have at most one term or clause per leaf between them. Each has width
at most the depth by `length_le_depth_of_mem_toDNF` and `length_le_depth_of_mem_toCNF`. -/
theorem length_toDNF_add_length_toCNF_le (t : DecisionTree ι Bool) :
    t.toDNF.length + t.toCNF.length ≤ t.leafCount := by
  rw [toCNF, DNF.negate, List.length_map]
  exact length_paths_le t []

/-- Each clause of the tree CNF mentions each variable at most once. -/
theorem nodup_of_mem_toCNF {t : DecisionTree ι Bool} {c : Clause ι} (hc : c ∈ t.toCNF) :
    (c.map Prod.fst).Nodup := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  simpa [Term.negate, Function.comp_def] using nodup_of_mem_toDNF hq

end Cslib.DecisionTree
