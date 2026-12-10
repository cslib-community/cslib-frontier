/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow

/-!
# Collected results: Cost-scaling minimum-cost flow and arc-fixing on WordRAM
-/

register_result "goldberg-tarjan-cost-scaling-min-cost-flow" where
  title := "Cost-scaling minimum-cost flow via ε-optimality on WordRAM and polynomial-time TM"
  topic := "combinatorial optimization"
  sources := [
    { paper := GoldbergTarjan1990,
      theorem := unverified,
      locator := unverified },
    { paper := Schrijver2003,
      theorem := "Theorem 12.1 and Corollary 12.1a",
      locator := "Chapter 12, Section 12.2, pp. 178–179 (Volume A, Part I)" }
  ]
  theorems := [
    Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.isMinCost_of_scaled_one_optimal,
    Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.exists_compSlackness_of_scaled_one_optimal,
    Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.relabel_count_le_three_mul_n,
    Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.refinePhase_spec,
    Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.costScale_spec,
    Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.CostFlowInstance.solve_eq_none_iff,
    Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.CostFlowInstance.solve_some_isMinCost,
    Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.program_spec,
    Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.computesListInTime_costScalingMinCostFlow
  ]
  corollaries := [
    Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.turingComputableInPolyTime_costScaling,
    Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.maxFlow_of_costScaling
  ]
  review := .recorded
  scope := "Deterministic, width-independent WordRAM (Program .standard 38, \
    not_readsWidth_program, isRandFree_program) solving arbitrary CostFlowInstance inputs \
    (arbitrary n : ℕ including n = 0, nonnegative capacities, signed integer costs and balances, \
    antiparallel arcs and self-loops admitted) via Goldberg–Tarjan successive cost scaling down \
    to ε = 1 on (n + 1)-scaled integer costs, discharging active vertices by admissible pushes \
    and relabels, certifying optimality via Schrijver Theorem 12.1 and Corollary 12.1a. Runs in \
    mcfTime n C = 50000 * (n + 1) ^ 3 * (Nat.log 2 ((n + 1) * (C + 1) + 2) + 1) + \
    50000 * (n + 1) ^ 3 instructions (O(n^3 log(n(C + 1) + 2)) under a dense n × n matrix \
    layout rather than sparse O(n^2 m log(nC)) or dynamic-tree O(n m log(n^2/m) log(nC))) at \
    every fitting word width Fits w inst.wordBound, lifting to \
    Turing.MultiTapeTM.ComputableInPolyTime on encCostFlowInstance and reducing integral \
    Network (Fin n) max-flow via maxFlow_of_costScaling. Weakly polynomial; strongly polynomial \
    outer arc-fixing loop is not compiled. Primary GoldbergTarjan1990 PDF locators are \
    unverified."

register_result "tardos-goldberg-tarjan-arc-fixing" where
  title := "Reduced-cost arc-fixing criterion and sharp (n - 1)ε boundary for ε-optimal flows"
  topic := "combinatorial optimization"
  sources := [
    { paper := Tardos1985,
      theorem := unverified,
      locator := unverified },
    { paper := GoldbergTarjan1990,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.priceFixed_of_abs_reducedCost_gt,
    Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.epsOptimal_agree_of_abs_reducedCost_ge,
    Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.sharpCycle_boundary_witness
  ]
  review := .recorded
  scope := "Pure combinatorial optimality theory on arbitrary finite CostNetwork V ℤ networks. \
    Proves that any arc with |c_π(u, v)| > (n - 1) * ε (for 2 ≤ |V|, 0 ≤ ε) is price-fixed to 0 \
    or cap(u, v) in every minimum-cost flow (priceFixed_of_abs_reducedCost_gt), that any arc \
    with |c_π(u, v)| ≥ 2 * n * ε agrees across all ε-optimal flows \
    (epsOptimal_agree_of_abs_reducedCost_ge), and constructs an explicit directed n-cycle witness \
    for every n ≥ 2 and ε > 0 showing that the threshold |c_π| = (n - 1) * ε fails to fix the arc \
    (sharpCycle_boundary_witness). Primary Tardos1985 and GoldbergTarjan1990 PDF locators are \
    unverified; no strongly polynomial machine loop is compiled."
