/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.ChongHanLam.Preservation

/-!
# A phase preserves the requirements (Chong, Han and Lam)
-/

register_result "chong-han-lam-phase-preservation" where
  title := "A phase of a thread of Chong, Han and Lam preserves the requirements R1 to \
    R5 on its lists"
  topic := "graph algorithms"
  sources := [
    { paper := ChongHanLam2001,
      theorem := "The claim of §5 that Phase j turns lists satisfying R1 to R5 for F_(j-1) \
        into lists satisfying them for F_j, for steps 1 to 3 of procedure Thread i. \
        Lemmas 5.1 to 5.9 are its proof in the paper",
      locator := "Journal of the ACM 48(2), §5: the claim on pp. 307–308, §5.1 on pp. 309–312 \
        with Lemmas 5.1 to 5.4 stated on pp. 309–311, §5.2 on pp. 312–314 with \
        Lemmas 5.5 and 5.6 stated on pp. 313 and 314, §5.3 on pp. 314–316 with \
        Lemmas 5.7 to 5.9 stated on pp. 314, 315 and 316, and steps 1 to 3 of \
        procedure Thread i on p. 317" }
  ]
  theorems := [
    Cslib.Multigraph.IsStaged.requirements_step
  ]
  corollaries := [
    Cslib.Multigraph.IsStaged.phase,
    Cslib.Algorithms.ChongHanLam.Phase.requirements_step
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-27 at commit 8d1d4f4b22 by a Claude agent that did not write \
    the code, in a separate context (agent review, not human review), against \
    ChongHanLam2001, Journal \
    of the ACM 48(2), pp. 305–317 (https://doi.org/10.1145/375827.375847; PDF of the journal \
    article, 27 pages, SHA-256 69d3e5fe, statements read from page images), and the Lean \
    declarations full, merged, mergedList, mergedThreshold, Kept, Redundant, cleanedList, \
    Survives, truncatedList, newThreshold, step, Phase, between, upTo, the registered \
    theorem and the two corollaries. The 6-point record is \
    https://github.com/cslib-community/cslib-frontier/pull/23089#issuecomment-8109888169. \
    Not checked: the proofs step by step, the build, and §6 of the paper. Confirmed faithful \
    with the deviations stated in scope."
  scope := "Graph facts only: no machine, no time and no processor bound. Not covered: \
    the schedule of §3.2, which says what stages each phase receives and when, \
    the algorithm of §5.4 as a whole, and the bounds of §6. step ends w σ I m c' \
    is one phase on the lists σ (a State of the entry \
    chong-han-lam-thread-requirements) that receives the forest edges I. Step \
    1(a): lists merge along the edges of I stored at both ends, the paper's full \
    edges. Step 1(b): a merged list with more than m entries is dropped. Step \
    2(a): a merged list that stores an edge of I at one end only is dropped. \
    Step 2(b): an entry is removed when its other entry is stored in a list that \
    is not dropped in steps 1(b) and 2(a), and either that list is its own or a \
    lighter edge is stored at both ends between the same two merged lists \
    (Redundant). Step 2(c): a list with no entry left below the least threshold \
    of the lists merged into it is dropped. Step 3: a list keeps its c' lightest \
    entries, its threshold becomes the minimum of that least threshold and the \
    weight of the lightest entry cut off, and entries not below the new \
    threshold are removed. Deviation in step 1(b): the paper has m = c ^ 2, \
    where c is the length bound before the phase. Here m is a parameter and the \
    theorem asks for c ^ 2 ≤ m, so that a program may test against a larger \
    bound. Step 2(b) in the paper removes internal and secondary external edges. \
    Redundant is the test that the paper describes for this on p. 312, stated on \
    the lists: the two entries of an edge in one list, and a lighter edge \
    between the same two lists. The entry does not claim that it removes exactly \
    those edges, only that the lists after the phase satisfy the requirements. \
    Phase ends w S N B I c g c' g' σ m bundles the assumptions: σ satisfies \
    Requirements for the forest B with length bound c; w is injective; B ∪ I \
    lies in msf ends w S and is ExitBounded (of the entry \
    chong-han-lam-lightest-leaving-edge-stages); a class of B that an edge of S \
    leaves has at least g vertices, with N ≤ (c + 1) * g, and a class of B ∪ I \
    at least g', with N ≤ (c' + 1) * g'; and c ^ 2 ≤ m. IsStaged.phase proves \
    Phase for stages B with IsStaged ends w S B a', a ≤ a' and (2 ^ (i - a) - 1) \
    ^ 2 ≤ m: the forest is upTo B a, the new edges are between B a a' (the \
    stages a + 1 to a'), N = 2 ^ i, c = 2 ^ (i - a) - 1, g = 2 ^ a, c' = 2 ^ (i \
    - a') - 1 and g' = 2 ^ a'. IsStaged.requirements_step is the claim of §5: \
    for injective w, such stages and m, and lists σ that satisfy Requirements \
    for upTo B a with size bound 2 ^ i and length bound 2 ^ (i - a) - 1, the \
    lists after the phase satisfy Requirements for upTo B a' with length bound 2 \
    ^ (i - a') - 1. Phase j of Thread i has a = a_(j-1) and a' = a_j, where a_j \
    = i - ⌊i / 2 ^ j⌋ and so i - a_j = ⌊i / 2 ^ j⌋; the theorem holds for every \
    a ≤ a' and every i, with truncated subtraction. An example in the file \
    applies it with the paper's test m = c ^ 2 to a first phase: the lists of \
    Phase 0 receive the first a' stages. Requirements is the structure of the \
    entry chong-han-lam-thread-requirements, with the deviations from the \
    paper's R1 to R5 stated there. Phase.requirements_step is the general form, \
    for any B and I with Phase. The proof follows Lemmas 5.1(i) and 5.2 to 5.9 \
    of the paper. Its steps are stated for these lists, are not restatements of \
    the lemmas, and are not registered. Lemma 5.1(ii) is not used: the list of a \
    cluster that is not the core cluster is removed by the test of Lemma 5.5, \
    for every tree."
