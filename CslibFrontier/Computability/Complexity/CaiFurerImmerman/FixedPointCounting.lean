/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.CaiFurerImmerman
public import CslibFrontier.Logics.FirstOrder.Operator.FixedPointCounting
import CslibFrontier.Logics.FirstOrder.FiniteVariable.FixedPointCounting

/-!
# A polynomial-time query that fixed-point logic with counting does not define

Fixed-point logic with counting (FPC) extends first-order logic by relations that are defined by
induction and by counting. On finite graphs it does not define every polynomial-time query. The
query here is `Cslib.Logic.FO.AdjMatrixSolvableGraphs`: does the system `A x = 1` have a solution
over `𝔽₂`, where `A` is the adjacency matrix of a finite simple graph?

A sentence of FPC that defines the query would be equivalent to a sentence of the infinitary
counting logic `C^k_{∞ω}` for some `k`
(`CslibFrontier.Logics.FirstOrder.FiniteVariable.FixedPointCounting`). No such sentence exists
(`CslibFrontier.Computability.Complexity.CaiFurerImmerman`).

Cai, Fürer and Immerman [CaiFurerImmerman1992] proved that inductive logic with counting does not
contain all polynomial-time graph properties (Remark 7.2, from Corollary 7.1). Their query is a
graph isomorphism problem. The logic here is `Cslib.Logic.FO.FPC.Formula`, with one sort of
variables for elements and numbers, and equal power with their logic is not proved. Atserias,
Bulatov and Dawar [AtseriasBulatovDawar2007] conclude from their Theorem 4 that fixed-point logic
with counting does not define the solvability of linear systems over a finite field. The query here
is a special case, which their theorem does not cover.

## Main results

* `Cslib.Logic.FO.FPC.adjMatrixSolvableGraphs_mem_P_not_definable`: the class is closed under
  isomorphism, its query language is in `P`, and no sentence of FPC defines it on the nonempty
  finite simple graphs.

## References

* [A. Atserias, A. Bulatov, A. Dawar, *Affine systems of equations and counting infinitary
  logic*][AtseriasBulatovDawar2007], Theorem 4.
* [J.-Y. Cai, M. Fürer, N. Immerman, *An optimal lower bound on the number of variables for graph
  identification*][CaiFurerImmerman1992], Corollary 7.1 and Remark 7.2.
-/

public section

open FirstOrder Language CategoryTheory Cslib.Complexity Cslib.Logic.FO.Ordered

namespace Cslib.Logic.FO.FPC

/-- **Fixed-point logic with counting does not define every polynomial-time query.** The class of
finite simple graphs for which `A x = 1` has a solution over `𝔽₂`, with `A` the adjacency matrix, is
closed under isomorphism, and its query language is in `P`. No sentence of fixed-point logic with
counting holds in exactly those nonempty finite simple graphs that belong to the class.

The empty graph belongs to the class. The third part does not ask what a sentence says about it: a
sentence that is wrong only on the empty graph is excluded too.

The existence of such a class is due to Cai, Fürer and Immerman [CaiFurerImmerman1992], Corollary
7.1 and Remark 7.2, for inductive logic with counting and a graph isomorphism problem. Atserias,
Bulatov and Dawar [AtseriasBulatovDawar2007], pp. 1–2, conclude the same for the solvability of
linear systems over a finite field. The class here is a special case, which their theorem does not
cover. The logic is `Cslib.Logic.FO.FPC.Formula`, with one sort of variables, and
a translation of their logic into it is not proved. -/
theorem adjMatrixSolvableGraphs_mem_P_not_definable :
    IsoClosed AdjMatrixSolvableGraphs ∧
      graphVocabulary.queryLanguage AdjMatrixSolvableGraphs ∈ P encStructure ∧
      ¬ ∃ φ : Formula Language.graph [] Empty,
        ∀ (V : Type) [Finite V] [Nonempty V] (G : SimpleGraph V),
          (letI := G.structure; Holds φ (Empty.elim : Empty → V)) ↔
            (⟨V, G.structure⟩ : Bundled.{0} Language.graph.Structure) ∈
              AdjMatrixSolvableGraphs := by
  obtain ⟨hiso, hP, hdef⟩ := adjMatrixSolvableGraphs_mem_P_not_infinitaryCountingDefinable.{0}
  refine ⟨hiso, hP, fun ⟨φ, hφ⟩ => ?_⟩
  obtain ⟨ψ, hfv, hψ⟩ := exists_infinitaryCountingFormula φ (Nat.le_succ _) Empty.elim
  refine hdef _ ⟨ψ, Set.subset_empty_iff.1 (hfv.trans (Set.range_eq_empty _).subset),
    fun V _ G a => ?_⟩
  have : Nonempty V := ⟨a 0⟩
  let := G.structure
  rw [hψ V a, ← hφ V G]
  exact iff_of_eq (congrArg _ (funext nofun))

end Cslib.Logic.FO.FPC
