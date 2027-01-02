/-
Copyright (c) 2027 Win Wang, Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang, Renfei Zhou
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.PRAM.MinimumSpanningForest
import CslibFrontier.Algorithms.PRAM.ComponentLabeling.PhaseTables
import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ThreadTables
import CslibFrontier.Algorithms.PRAM.Sort.Cole
import CslibFrontier.Algorithms.PRAM.ComponentLabeling.LiuTarjanProgram

/-!
# Collected results for PRAM algorithms
-/

register_result "pram-crew-minimum-spanning-forest" where
  title := "Minimum spanning forest and flat component labels in logarithmic CREW PRAM time"
  topic := "graph algorithms"
  original := true
  sources := [
    { paper := ChongHanLam2001,
      theorem := "§§3–5 and Corollary 6.1 (O(log n)-time, O((n + m) log n)-processor EREW MST; \
        background)",
      locator := "Journal of the ACM 48(2), §§3–5 pp. 302–317, Corollary 6.1 p. 318 \
        (Theorem 6.1 p. 320 is the separate linear-processor EREW result)" }
  ]
  theorems := [
    Cslib.PRAM.MinimumSpanningForest.program_spec
  ]
  corollaries := [
    Cslib.PRAM.MinimumSpanningForest.encode_input
  ]
  review := .recorded
  scope := "Independent synchronous CREW PRAM formulation adapting ChongHanLam2001 §§3–5. \
    For every dimension pair (n, m), program n m : Program (workers n m) takes an arbitrary \
    undirected multigraph (allowing self-loops, parallel edges, and isolated vertices) with \
    distinct unsigned integer weights of width bits n m ≤ 9 * logSize n m, preserves the three \
    input columns, marks the edges of the minimum spanning forest msf ends wt Finset.univ, \
    proves total-weight optimality over all spanning forests, and outputs flat component \
    labels. With S = n + m + 2 and L = logSize n m = ⌈log₂ S⌉, Costs bounds time by \
    656000 * L, processors by 30 * S * L, active work by workers n m * cost.time, and peak \
    live words (shared allocation plus local registers) by 306 * S * L; encode_input shows \
    every injective unsigned word weighting fits the input contract. Departures from \
    ChongHanLam2001 Corollary 6.1 (p. 318): (1) both Corollary 6.1 and the linear-processor \
    Theorem 6.1 (p. 320) are EREW PRAM results, whereas program_spec executes under .crew \
    (Cslib.PRAM.WriteRule enforces exclusive writes without an exclusive-read check); \
    (2) edge weights are bounded unsigned integer words sorted by digit sorting rather than \
    arbitrary real weights in the comparison model; (3) program n m is non-uniform static \
    lane code per (n, m) excluding code generation and instruction storage; (4) the schedule \
    is a dyadic overlapping variant accepting arbitrary multigraphs. Theorem 6.1's \
    linear-processor EREW result is not claimed."

register_result "pram-chong-han-lam-phase-tables" where
  title := "Table-recurrence implementation of one Chong–Han–Lam thread phase"
  topic := "graph algorithms"
  original := true
  sources := [
    { paper := ChongHanLam2001,
      theorem := "Steps 1–3 of procedure Thread i and proof of Lemma 6.1 (background)",
      locator := "Journal of the ACM 48(2), §4 pp. 305–307, §5.4 p. 317, and proof of \
        Lemma 6.1 p. 318" }
  ]
  theorems := [
    Cslib.PRAM.ComponentLabeling.ListPhase.Encodes.step
  ]
  corollaries := [
    Cslib.PRAM.ComponentLabeling.ListPhase.Encodes.ptr_perm
  ]
  review := .recorded
  scope := "Pure table-recurrence realization of one phase of a Chong–Han–Lam thread without \
    assigning a PRAM machine or running-time bound. Encodes represents the circular linked \
    lists of a thread state by three tables (pres, succ, thr) indexed by edge entries \
    Fin (2 * m). Under stored weights below top, accurate incoming edge flags inI, and the \
    forest condition that no full incoming edge closes a circuit with old groups and other \
    full incoming edges, Encodes.step proves that the derived tables pres', succ' m, and nthr \
    encode Algorithms.ChongHanLam.step with merged-list length cutoff 2 ^ a.R and retention \
    cap a.cap; Encodes.ptr_perm shows pointer crossing permutes the stored entries. \
    Departures from ChongHanLam2001 §5.1 and Lemma 6.1 proof: uses pointer-doubling window \
    folds with the least entry number as leader, replaces §5.1's sorting by mate list \
    identities with per-entry minima in step 2(b), and implements step 3(a) selection by \
    counting strictly lighter cleaned entries."

register_result "pram-chong-han-lam-thread-tables" where
  title := "Table-recurrence iteration across all phases of a Chong–Han–Lam thread"
  topic := "graph algorithms"
  original := true
  sources := [
    { paper := ChongHanLam2001,
      theorem := "Procedure Thread i across phases and proof of Lemma 6.1 (background)",
      locator := "Journal of the ACM 48(2), §3 pp. 302–305, §5 pp. 307–317, and §6 pp. 317–318" }
  ]
  theorems := [
    Cslib.PRAM.ComponentLabeling.ListPhase.encodes_run
  ]
  corollaries := [
    Cslib.PRAM.ComponentLabeling.ListPhase.encodes_initial,
    Cslib.PRAM.ComponentLabeling.ListPhase.Encodes.mem_output
  ]
  review := .recorded
  scope := "Iterates the ListPhase table recurrences (run) across phases 0 through j of \
    thread i given incoming report flags inI for earlier Borůvka stages. For injective edge \
    weights below top on a loopless, parallel-edge-free edge set S with 2 * m ≤ 2 ^ R0 and an \
    encoded initial full-list state (supplied by encodes_initial), encodes_run proves that \
    the output tables after phase j encode Algorithms.ChongHanLam.lists, and \
    Encodes.mem_output reads output membership from the two entries of each edge. Departures \
    from ChongHanLam2001: Phase 0 applies the phase recurrences for R0 doubling rounds with \
    no incoming edges instead of sorting adjacency lists (§6, pp. 317–318); subsequent phases \
    use lengthTest c = (c + 1) ^ 2 (giving 2 ^ (2 * k) for c = 2 ^ k - 1, clipped at R0 \
    doubling rounds) rather than c ^ 2, which can change individual reports while preserving \
    the Borůvka stage guarantee; scheduling earlier reports and PRAM time bounds are not \
    proved in this module."

register_result "pram-cole-crew-merge-sort" where
  title := "Logarithmic-span CREW PRAM merge sort on power-of-two distinct words"
  topic := "algorithms"
  original := true
  sources := [
    { paper := Cole1988,
      theorem := unverified,
      locator := "SIAM Journal on Computing 17(4), 1988, pp. 770–785, §2" }
  ]
  theorems := [
    Cslib.PRAM.Cole.Layout.program_spec
  ]
  corollaries := [
    Cslib.PRAM.Cole.roundLimit_eq
  ]
  review := .recorded
  scope := "Native synchronous CREW PRAM merge sort adapting Cole1988 §2. For height H and \
    N = 2 ^ H distinct w-bit unsigned word keys (with M ≤ 2 ^ w) on P ≥ 7 * bankSize H = \
    14 * N processors, Layout.program_spec proves that layout.program executes under .crew \
    within limit H M (3 * H five-stage rounds plus input/output copies; roundLimit_eq gives \
    4338 steps, 5 + 4708 * bankSize H active work, and M + 56 * bankSize H live words per \
    round, hence O(log N + 1) time, O(N (log N + 1)) active word work, and M + O(N) live \
    words), writes only output ∪ scratch, and outputs a strictly increasing permutation of \
    the input array. Departures from Cole1988 §2: restricts input length to N = 2 ^ H with \
    distinct bounded unsigned word keys rather than arbitrary n comparison-model keys; uses \
    14 * N rather than n processors; uses a three-stage advance per level, rank-search \
    windows of up to six entries in each direction, and separate barriers for the two rank \
    columns; supplies static non-uniform job lists and lane code per (H, M, P) excluded from \
    execution bounds; and charges word instructions without a separate comparison bound."

register_result "pram-liu-tarjan-s-component-labeling" where
  title := "Shared-memory PRAM implementation of Liu–Tarjan Algorithm S for component labeling"
  topic := "graph algorithms"
  original := true
  sources := [
    { paper := LiuTarjan2022,
      theorem := "Algorithm S and Theorem 6 (background)",
      locator := "arXiv:1812.06177v5, §3 and §4.1" }
  ]
  theorems := [
    Cslib.PRAM.ComponentLabeling.LiuTarjan.Workspace.program_spec
  ]
  corollaries := [
    Cslib.PRAM.ComponentLabeling.LiuTarjan.labelingLimitWithin_time,
    Cslib.PRAM.ComponentLabeling.LiuTarjan.labelingLimitWithin_work,
    Cslib.PRAM.ComponentLabeling.LiuTarjan.labelingLimitWithin_space,
    Cslib.PRAM.ComponentLabeling.LiuTarjan.Workspace.crcwBackend_limit
  ]
  review := .recorded
  scope := "Synchronous shared-memory PRAM implementation of LiuTarjan2022 Algorithm S, \
    parameterized by a MinimumScatter.Backend scatter (with Workspace.crcwBackend \
    instantiating .minCrcw on 2 * n + e processors and 0 extra scratch words, also handling \
    n = 0). For n > 0 vertices, e edge slots with enable flags, an arbitrary incoming parent \
    map old, M ≤ 2 ^ w, and P ≥ 2 * n + e lanes, Workspace.program_spec produces flat \
    component labels matching EqvGen.setoid edge (where edge includes both old links and \
    enabled edges) in at most r = min (2 * Nat.clog 2 n) (maxComponentDiameter edge) rounds, \
    modifying only labels ∪ work.scratch, with exact resource formulas in \
    labelingLimitWithin_{time,work,space} (O((1 + r)(1 + log(n + e))) time, \
    O(n + e + r(n + e + n log n)) work, and M + O(n + e) live words under \
    MinimumScatter.Backend.crcw; worst-case bound crcwLimit via crcwBackend_limit). \
    Departures from LiuTarjan2022 Algorithm S and Theorem 6: runs a fixed Nat.clog 2 n \
    simultaneous pointer-jumping shortcuts per round instead of testing after each shortcut \
    whether any parent changed; runs an explicit crossing-edge reduction over all e edge \
    slots initially and after each round (charging the initial test even at diameter zero \
    and adding an O(log(n + e)) per-round factor); accepts arbitrary incoming links old and \
    enable flags; and executes supplied non-uniform lane code excluding code generation and \
    instruction storage."
