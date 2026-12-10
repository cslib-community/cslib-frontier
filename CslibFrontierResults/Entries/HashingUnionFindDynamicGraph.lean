/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.DataStructure.Dictionary.CuckooPseudoforestAndTabulation
import CslibFrontier.DataStructure.DisjointSet.InverseAckermannLowerBound
import CslibFrontier.DataStructure.DynamicGraph.WordRAM.DecrementalSSSPAndMatching
import CslibFrontier.DataStructure.DynamicGraph.WordRAM.HolmConnectivity.EulerTourAVL

/-!
# Collected results: cuckoo/tabulation hashing, union-find lower bound, and Word-RAM dynamic graphs
-/

open Cslib.DataStructure.Dictionary.CuckooAndTabulation in
register_result "cuckoo-pseudoforest-and-capacitated-placement" where
  title := "Hall–Hakimi and pseudoforest characterizations of capacitated (d, b)- and \
    (2, 1)-cuckoo hashing"
  topic := "data structures"
  sources := [
    { paper := Hakimi1965, theorem := unverified, locator := unverified },
    { paper := FotakisPaghSandersSpirakis2005, theorem := unverified, locator := unverified },
    { paper := DietzfelbingerWeidling2007, theorem := unverified, locator := unverified },
    { paper := PaghRodler2004, theorem := unverified, locator := unverified }
  ]
  theorems := [
    isCapacitatedPlaceable_tfae,
    isCuckooPlaceable_iff_pseudoforest,
    isCuckooPlaceable_insert_iff,
    twoTableCuckoo_iff_card_le_add
  ]
  corollaries := [
    card_cuckooComponent_le_inducedEdgeCount_add_one
  ]
  review := .recorded
  reviewNote := "Bibliographic metadata only; not yet checked against the primary sources by a \
    non-author."
  scope := "Zero-Real, computable finite combinatorial characterizations: 3-way Hall–Hakimi \
    equivalence for capacitated (d, b)-cuckoo hypergraph placement (isCapacitatedPlaceable_tfae), \
    computable connected-component pseudoforest equivalence for (2, 1)-cuckoo multigraphs \
    including self-loops and parallel edges (isCuckooPlaceable_iff_pseudoforest), dynamic \
    single-key insertion dichotomy (isCuckooPlaceable_insert_iff), and two-table bipartite \
    specialization (twoTableCuckoo_iff_card_le_add). Deterministic combinatorial characterizations \
    only; random-graph load thresholds and Word-RAM runtime are not claimed."

register_result "simple-tabulation-kwise-and-four-tuple-dichotomy" where
  title := "Simple tabulation hashing is exactly 3-wise independent with an XOR-rectangle \
    4-tuple dichotomy"
  topic := "data structures"
  sources := [
    { paper := PatrascuThorup2012, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.DataStructure.Dictionary.CuckooAndTabulation.isExactKWiseSimpleTab_of_le_three,
    Cslib.DataStructure.Dictionary.CuckooAndTabulation.simpleTab_fourTuple_dichotomy,
    Cslib.DataStructure.Dictionary.CuckooAndTabulation.isExactFourWiseSimpleTab_iff
  ]
  review := .recorded
  reviewNote := "Bibliographic metadata only; not yet checked against the primary source by a \
    non-author."
  scope := "Zero-Real finite counting over table families: exact k-wise independence of simple \
    tabulation hashing for k ≤ 3 and c ≥ 1 characters over every finite AddCommGroup \
    (isExactKWiseSimpleTab_of_le_three), exact IsEvenQuad 4-tuple independence dichotomy over \
    elementary abelian 2-groups (simpleTab_fourTuple_dichotomy), and exact 4-wise classification \
    c ≤ 1 ∨ Fintype.card α ≤ 1 over every nontrivial finite AddCommGroup \
    (isExactFourWiseSimpleTab_iff). Concentration bounds and Word-RAM runtime are not claimed."

register_result "three-wise-linear-probing-log-lower-bound" where
  title := "Exact 3-wise independent Boolean affine hashing incurs Ω(log m) average \
    linear-probing cost"
  topic := "data structures"
  sources := [
    { paper := PatrascuThorup2010, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.DataStructure.Dictionary.CuckooAndTabulation.affineBitHash_threeWise,
    Cslib.DataStructure.Dictionary.CuckooAndTabulation.affineBitHash_linearProbing_omega_log
  ]
  corollaries := [
    Cslib.DataStructure.Dictionary.CuckooAndTabulation.linearProbeOccupiedList_perm,
    Cslib.DataStructure.Dictionary.CuckooAndTabulation.mem_linearProbeOccupiedList_of_overflow,
    Cslib.DataStructure.Dictionary.CuckooAndTabulation.threeQuarterKeyList_spec
  ]
  review := .recorded
  reviewNote := "Bibliographic metadata only; not yet checked against the primary source by a \
    non-author."
  scope := "Zero-Real exact counting over AffineSeed for Boolean affine hashing affineBitHash \
    into 2 ^ b slots at constant load 3 / 4: exact 3-wise independence (affineBitHash_threeWise), \
    insertion-order invariance of linear-probing occupied slots (linearProbeOccupiedList_perm), \
    and exact integer average-probe lower bound 1 + (b - 3) / 256 (Ω(log₂ m)) \
    (affineBitHash_linearProbing_omega_log). Upper bounds under 5-wise independence and Word-RAM \
    runtime are not claimed here."

register_result "disjoint-set-two-param-inverse-ackermann-lower-bound" where
  title := "Two-parameter Ω(m · α(m, n)) lower bound and Θ(m · α(m, n)) pincer for disjoint-set \
    forests"
  topic := "data structures"
  sources := [
    { paper := Tarjan1979, theorem := unverified, locator := unverified },
    { paper := TarjanVanLeeuwen1984, theorem := unverified, locator := unverified },
    { paper := Seidel2006, theorem := unverified, locator := unverified },
    { paper := Tarjan1975, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.DataStructure.DisjointSet.LowerBound.exists_standardCompressions_valid,
    Cslib.DataStructure.DisjointSet.LowerBound.exists_validForestExec_hardSchedule,
    Cslib.DataStructure.DisjointSet.LowerBound.pathHalving_and_pathSplitting_omega_inverseAckermann,
    Cslib.DataStructure.DisjointSet.LowerBound.unionFind_twoParam_inverseAckermann_pincer,
    Cslib.DataStructure.DisjointSet.LowerBound.not_exists_linear_bound_unionFind
  ]
  corollaries := [
    Cslib.DataStructure.DisjointSet.LowerBound.le_inverseAckermannTwo_hardParams,
    Cslib.DataStructure.DisjointSet.LowerBound.inverseAckermannTwo_hardParams_le,
    Cslib.DataStructure.DisjointSet.LowerBound.colorCrossings_coarse_add_one_le,
    Cslib.DataStructure.DisjointSet.LowerBound.runSameList_total_le_linear
  ]
  review := .recorded
  reviewNote := "Bibliographic metadata only; not yet checked against the primary sources by a \
    non-author."
  scope := "Zero-Real, computable lower bound in the separable ancestor-rewiring colored pointer \
    forest model covering full path compression, path halving, and path splitting, paired with \
    the matching two-parameter inverse-Ackermann pincer m * Nat.inverseAckermannTwo m N ≤ 2 * \
    steps on concrete UnionFind.run (UnionFind.init N), superlinearity at every density q : ℕ, \
    and a linear 4 * qs.length + n pure-query contrast. Cell-probe lower bounds outside the \
    separable pointer-machine model are not claimed."

register_result "even-shiloach-decremental-sssp-wordram" where
  title := "Even–Shiloach deterministic Word-RAM decremental bounded-distance SSSP"
  topic := "data structures"
  sources := [
    { paper := EvenShiloach1981, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.DataStructure.DynamicGraph.exactTruncatedDist_eq_of_bellman,
    Cslib.DataStructure.DynamicGraph.evenShiloachImpl_space,
    Cslib.DataStructure.DynamicGraph.evenShiloachImpl_charge,
    Cslib.DataStructure.DynamicGraph.evenShiloach_queryDist_worstCase
  ]
  corollaries := [
    Cslib.DataStructure.DynamicGraph.evenShiloachImpl_initTime,
    Cslib.DataStructure.DynamicGraph.evenShiloachImpl_initPotential,
    Cslib.DataStructure.DynamicGraph.exactTruncatedDist_le_of_weightedReach,
    Cslib.DataStructure.DynamicGraph.weightedReach_exactTruncatedDist
  ]
  review := .recorded
  reviewNote := "Bibliographic metadata only; not yet checked against the primary source by a \
    non-author."
  scope := "Certified WordRAM.StateTransitionImpl (evenShiloachImpl over Basis.exact, lifting via \
    StateTransitionImpl.toStandard) implementing decrementalSSSPSpec for directed \
    positively-weighted multigraphs with distance cap capD, using evenShiloachSpace n mCap = \
    13 * n + 6 * mCap + 1 words, worst-case ≤ 12 instruction queryDist queries \
    (evenShiloach_queryDist_worstCase), and O(log n) amortized deleteEdge/increaseWeight funded \
    by the finalize charge O((n + mCap) · (capD + 1) · (log n + 1)) via FibonacciHeap.impl. The \
    1981 paper treats unweighted undirected graphs; this formalization extends the maintenance \
    scheme to positively-weighted directed multigraphs via a Fibonacci heap."

register_result "neiman-solomon-dynamic-matching-wordram" where
  title := "Neiman–Solomon deterministic Word-RAM fully dynamic (3/2)-approximate matching"
  topic := "data structures"
  sources := [
    { paper := NeimanSolomon2016, theorem := unverified, locator := unverified },
    { paper := Berge1957, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.DataStructure.DynamicGraph.two_mul_opt_le_three_mul_card_of_no_len3_aug,
    Cslib.DataStructure.DynamicGraph.neimanSolomonImpl_space,
    Cslib.DataStructure.DynamicGraph.neimanSolomonImpl_charge,
    Cslib.DataStructure.DynamicGraph.neimanSolomon_matchedMate_worstCase,
    Cslib.DataStructure.DynamicGraph.neimanSolomon_matchingSize_worstCase
  ]
  corollaries := [
    Cslib.DataStructure.DynamicGraph.neimanSolomonImpl_initTime,
    Cslib.DataStructure.DynamicGraph.neimanSolomonImpl_initPotential
  ]
  review := .recorded
  reviewNote := "Bibliographic metadata only; not yet checked against the primary sources by a \
    non-author."
  scope := "Certified WordRAM.StateTransitionImpl (neimanSolomonImpl over Basis.exact, lifting \
    via StateTransitionImpl.toStandard) implementing dynamicMatchingSpec for handle-addressed \
    undirected dynamic graphs, maintaining a matching with no length-1 or length-3 augmenting \
    paths (2 * |M*| ≤ 3 * |M|, two_mul_opt_le_three_mul_card_of_no_len3_aug) in \
    neimanSolomonSpace words with worst-case ≤ 10 instruction matchedMate queries \
    (neimanSolomon_matchedMate_worstCase), worst-case ≤ 8 instruction matchingSize queries \
    (neimanSolomon_matchingSize_worstCase), and O(√m) amortized update charge \
    neimanSolomonCharge. Worst-case (de-amortized) update bounds and (1 + ε)-approximations are \
    not claimed."

register_result "holm-connectivity-euler-tour-avl-step" where
  title := "Step toward Holm–de Lichtenberg–Thorup dynamic connectivity (Part 1/3): spec, \
    halving bounds, and Word-RAM AVL Euler-tour primitives"
  topic := "data structures"
  sources := [
    { paper := HolmDeLichtenbergThorup2001, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.DataStructure.DynamicGraph.HolmConnectivity.reachBool_eq_true_iff,
    Cslib.DataStructure.DynamicGraph.HolmConnectivity.NodeTree.ht_le_two_log_add_five,
    Cslib.DataStructure.DynamicGraph.HolmConnectivity.hlt_binary_halving,
    Cslib.DataStructure.DynamicGraph.HolmConnectivity.hlt_level_succ_le_log2,
    Cslib.DataStructure.DynamicGraph.HolmConnectivity.findRootP_spec,
    Cslib.DataStructure.DynamicGraph.HolmConnectivity.findFlaggedP_spec,
    Cslib.DataStructure.DynamicGraph.HolmConnectivity.updateAncestorsP_spec,
    Cslib.DataStructure.DynamicGraph.HolmConnectivity.joinP_spec,
    Cslib.DataStructure.DynamicGraph.HolmConnectivity.splitAtP_spec,
    Cslib.DataStructure.DynamicGraph.HolmConnectivity.join2P_spec
  ]
  review := .recorded
  reviewNote := "Bibliographic metadata only; not yet checked against the primary source by a \
    non-author."
  scope := "Intermediate step (Part 1 of 3) toward a Word-RAM formalization of \
    Holm–de Lichtenberg–Thorup deterministic fully dynamic connectivity; does not establish the \
    full polylogarithmic dynamic connectivity data structure (which remains for Parts 2–3). \
    Covers the handle-addressed dynamic connectivity specification (connectivitySpec, \
    reachBool_eq_true_iff), AVL height and binary-halving level bounds \
    (NodeTree.ht_le_two_log_add_five, hlt_binary_halving, hlt_level_succ_le_log2), flat Word-RAM \
    arena bounds (holmSpace), and Memory.Triple correctness and cost specifications for \
    findRootP, findFlaggedP, updateAncestorsP, joinP, splitAtP, and join2P."
