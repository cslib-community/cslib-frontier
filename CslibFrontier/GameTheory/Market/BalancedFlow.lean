/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Market.BalancedFlow.BipartiteNetwork
public import CslibFrontier.GameTheory.Market.BalancedFlow.Balanced
public import CslibFrontier.GameTheory.Market.BalancedFlow.DivideAndConquer
public import CslibFrontier.GameTheory.Market.BalancedFlow.TightSetSearch
public import CslibFrontier.GameTheory.Market.BalancedFlow.Rationality

/-!
# Equality networks, tight sets, balanced flows, and rational equilibria in linear Fisher markets

Umbrella module re-exporting the combinatorial network-flow infrastructure of the Devanur–
Papadimitriou–Saberi–Vazirani (DPSV) algorithm ([Vazirani2007], Chapter 5):

* `BalancedFlow.BipartiteNetwork`: `FlowVertex`, `bipCap`, cut/neighborhood helpers, min-cut
  exchange lemmas, `IsBipFlow`/`RealFlow` bridge, `exists_nat_bipFlow`, and `MaxFlowQuery` oracle.
* `BalancedFlow.Balanced`: equality network `N(p)` (**Lemma 5.2**), tight sets and the Invariant
  (**Lemma 5.3**, `maximalTightSet`), and balanced flows (**Lemma 5.4**, **Theorem 5.5**).
* `BalancedFlow.DivideAndConquer`: `balancedFlowProgram` (**Lemmas 5.6–5.7 / Theorem 5.8**).
* `BalancedFlow.TightSetSearch`: `scaledSubnetwork`, `minTightRatio`, `findTightSetProgram`
  (**Lemmas 5.9–5.11**).
* `BalancedFlow.Rationality`: **Lemma 5.12** and **Theorem 5.1 part 4**.

## References

* [Vazirani2007]
-/
