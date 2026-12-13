/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.Basic
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.BareissMMatrix
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.MarkovChain
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.Determinacy
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.PermAttractor
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.PermEval
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.Exactness

/-!
# LP-Free Order-Based Simple Stochastic Games: Theory and Exact M-Matrix Bareiss Elimination

This umbrella module re-exports the mathematical theory underlying the LP-free permutation-order
method for Simple Stochastic Games (SSGs): sharpening the integer bit-complexity of fraction-free
Bareiss–Jordan elimination on absorbing half-average Markov systems to the exact uniform `2 ^ r`
bound, establishing positional determinacy for arbitrary (possibly non-stopping) SSGs, and
repairing naive monotonicity on non-stopping SSGs via an exact combinatorial trap-exclusion
characterization.

## Overview

1. `Theory.Basic`: SSG semantics (`SSGVertexType`, `SimpleStochasticGame`,
   `SimpleStochasticGame.IsTrap`, `SimpleStochasticGame.IsStopping`), Bellman operator
   `SimpleStochasticGame.bellmanOp`, `SimpleStochasticGame.stopping_unique_value`, and finite
   inflationary `Finset` fixed-point lemmas.
2. `Theory.BareissMMatrix`: sharp `2 ^ r` no-pivot M-matrix Bareiss theorem
   (`IsHalfAvgAbsorbing`, `IsHalfAvgSystem`, `bareissMatrix_prefix_bounds`,
   `bareissElimCols_halfAvgSystemTable`, `mmatrix_bareiss_nopivot_bound`,
   `mmatrix_bareiss_multiword_digits`).
3. `Theory.MarkovChain`: exact Markov-chain valuation (`SimpleStochasticGame.chainVal`),
   harmonic uniqueness (`SimpleStochasticGame.chainVal_eq_of_harmonic`), and positional
   saddle-point game values (`SimpleStochasticGame.IsSaddlePair`,
   `SimpleStochasticGame.IsGameValue`, `SimpleStochasticGame.gameValue_unique`).
4. `Theory.Determinacy`: discounted `λ`-SSG positional determinacy, algebraic `λ → 1⁻` positional
   determinacy (`SimpleStochasticGame.exists_gameValue`), and Bellman optimality
   (`SimpleStochasticGame.isGameValue_bellmanOp`).
5. `Theory.PermAttractor`: nested random-cut MAX-attractors (`SimpleStochasticGame.permAttr`,
   `SimpleStochasticGame.permRank`), induced strategies, and attractor witnesses
   (`SimpleStochasticGame.IsAttrWitness`).
6. `Theory.PermEval`: active reduced chain
   (`SimpleStochasticGame.permActiveMatrix_isHalfAvgAbsorbing`), Bareiss permutation valuation
   (`SimpleStochasticGame.evalPerm`), and
   `SimpleStochasticGame.evalPerm_eq_chainVal_of_attrWitness`.
7. `Theory.Exactness`: trap-augmented soundness and completeness for general non-stopping SSGs
   (`SimpleStochasticGame.lpFree_trapAugmented_sound_and_complete`), plain monotonicity
   equivalence on stopping SSGs (`SimpleStochasticGame.lpFree_exact_iff_stopping`), and
   strategy-parametric completeness (`SimpleStochasticGame.exists_perm_complete_for_attrWitness`).

## Implementation notes

* The theory is factored into seven cohesive submodules (`Basic`, `BareissMMatrix`, `MarkovChain`,
  `Determinacy`, `PermAttractor`, `PermEval`, `Exactness`) along its dependency DAG, with this
  file serving solely as a public re-export umbrella.

## References

* A. Condon, *The Complexity of Stochastic Games*, Information and Computation 96(2),
  pp. 203–224, 1992.
* H. Gimbert and F. Horn, *Solving Simple Stochastic Games with Few Random Vertices*,
  Logical Methods in Computer Science 5(2:9), 2009.
* [A. Schrijver, *Theory of Linear and Integer Programming*][Schrijver1986].
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to
  Algorithms*][CLRS2009].
-/
