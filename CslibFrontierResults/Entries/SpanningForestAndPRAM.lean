/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.SpanningForestAndPRAM

/-!
# Logspace / `L`-uniform `NC²` minimum spanning forest and `CREW` Brent scheduling
-/

register_result "threshold-cycle-property-msf" where
  title := "Cycle-property threshold characterization of the canonical tie-broken minimum \
    spanning forest on weighted multigraphs"
  topic := "graph algorithms"
  sources := [
    { paper := Kruskal1956,
      theorem := "Construction A and Main Theorem (uniqueness and optimality of greedy spanning \
        tree under distinct edge lengths)",
      locator := "Proc. Amer. Math. Soc. 7(1):48–50 (Feb. 1956), JSTOR scan \
        (cmat.edu.uy/~marclan/TAG/Sellanes/Kruskal.pdf), pp. 48–50 (PDF pp. 2–4)" },
    { paper := NisanTaShma1995,
      theorem := "Section 2.3, Claim 2.4.1 (spanning-forest edge membership via non-connectivity \
        in strictly lighter subgraph)",
      locator := "Chicago Journal of Theoretical Computer Science 1995, Article 1 \
        (cjtcs.cs.uchicago.edu/articles/1995/1/cj95-01.pdf), §2.3 pp. 5–6 (PDF pp. 7–8)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.ParallelMSF.canonicalThresholdMSF_isMinSpanningForest
  ]
  corollaries := [
    Cslib.Circuits.Boolean.ParallelMSF.canonicalMSFMask_map_weightedEdges
  ]
  review := .recorded
  reviewNote := "Primary open-access PDFs for Kruskal1956 (JSTOR scan, SHA-256 2f6272b0) and \
    NisanTaShma1995 (CJTCS 1995-1 PDF, SHA-256 514d5938) inspected by author for locator \
    recording; textbook reference CLRS2009 Chapter 23 is paywalled and omitted from sources; \
    awaits independent non-author source check."
  scope := "For every finite weighted multigraph edge list es : List (WeightedEdge n ℕ) (allowing \
    self-loops, parallel edges, equal weights, and disconnected components), selecting each \
    non-loop edge e_i whose endpoints are disconnected in strictLighterGraph es i (under \
    quadratic index tie-breaking msfTieWeight m w i = (m * m + 1) * w + i) yields an exact \
    IsMinSpanningForest with respect to the original weights. Kruskal1956 proves uniqueness and \
    optimality of Construction A on connected graphs with distinct positive real edge lengths; \
    NisanTaShma1995 Claim 2.4.1 states the non-connectivity edge characterization for the \
    unweighted lexicographically first spanning forest; textbook cycle-property presentation in \
    CLRS2009 Chapter 23 is uninspected locally."

register_result "msf-in-logspace-and-nc2" where
  title := "Minimum spanning forest search in FL and decision problems in L and L-uniform NC²"
  topic := "space complexity"
  sources := [
    { paper := Reingold2008,
      theorem := "Section 4, Theorem 4.1 (USTCON ∈ L)",
      locator := "Author PDF dated 2008-05-03 \
        (omereingold.wordpress.com/wp-content/uploads/2014/10/sl.pdf), §4 p. 12" },
    { paper := NisanTaShma1995,
      theorem := "Section 2.3, Lemma 2.4 and Claim 2.4.1 (spanning forest reduces to USTCON)",
      locator := "Chicago Journal of Theoretical Computer Science 1995, Article 1 \
        (cjtcs.cs.uchicago.edu/articles/1995/1/cj95-01.pdf), §2.3 pp. 5–6 (PDF pp. 7–8)" },
    { paper := Borodin1977,
      theorem := "Section 2, Theorem 2 and Remark (space-S(n) machines have uniform \
        depth-O(S(n)²) circuits)",
      locator := "SIAM J. Comput. 6(4):733–744 (December 1977), §2 pp. 734–735" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.ParallelMSF.computableInLogSpace_canonicalMSFMask,
    Cslib.Circuits.Boolean.ParallelMSF.MinSpanningForestEdgeMem_mem_L,
    Cslib.Circuits.Boolean.ParallelMSF.MinSpanningForestWeightLe_mem_L,
    Cslib.Circuits.Boolean.ParallelMSF.MinSpanningForestEdgeMem_image_mem_LUniformNC_two,
    Cslib.Circuits.Boolean.ParallelMSF.MinSpanningForestWeightLe_image_mem_LUniformNC_two
  ]
  review := .recorded
  reviewNote := "Primary open-access PDFs for Reingold2008 (sl.pdf, SHA-256 06abf428), \
    NisanTaShma1995 (CJTCS 1995-1 PDF, SHA-256 514d5938), and Borodin1977 (SIAM J. Comput. \
    6(4):733–744, UToronto copy, SHA-256 aa959119) inspected by author for locator recording; \
    awaits independent non-author source check."
  scope := "Unconditional deterministic MultiTapeTM logspace (FL / L) and fan-in-2 De Morgan \
    LogspaceUniformNC 2 membership for canonical minimum spanning forest search \
    (canonicalMSFMask), edge-membership decision (MinSpanningForestEdgeMem), and total-weight \
    threshold decision (MinSpanningForestWeightLe) on arbitrary binary-encoded weighted \
    multigraphs (RawWeightedMultigraph, WeightedGraphEdgeQuery, WeightedGraphWeightBound via \
    enc_structure, allowing self-loops, parallel edges, equal weights, and disconnected \
    components). Combines NisanTaShma1995's spanning-forest reduction to USTCON (extended to \
    weighted multigraphs via quadratic tie-breaking), Reingold2008's USTCON ∈ L, and Borodin1977's \
    simulation L ⊆ NL ⊆ LogspaceUniformNC 2."

register_result "brent-crew-work-span-scheduling" where
  title := "Brent work-span scheduling bounds on synchronous CREW active-task DAGs"
  topic := "algorithms"
  sources := [
    { paper := Brent1974,
      theorem := "Section 4, Lemma 2 (p-processor scheduling bound t + (q - t) / p)",
      locator := "J. ACM 21(2):201–206 (April 1974), author PDF \
        (maths-people.anu.edu.au/~brent/pd/rpb022.pdf), §4 p. 204" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.ParallelMSF.greedy_makespan_le_of_crewSchedule,
    Cslib.Circuits.Boolean.ParallelMSF.exists_brentSchedule_of_crewSchedule
  ]
  review := .recorded
  reviewNote := "Primary open-access PDF for Brent1974 (rpb022.pdf, SHA-256 17548bc4) inspected \
    by author for locator recording; textbook reference CLRS2009 Theorem 27.1 is paywalled and \
    omitted from sources; awaits independent non-author source check."
  scope := "Instantiates Brent's scheduling lemma (CslibFrontier.Algorithms.Lean.Scheduling.Brent) \
    on the unit-time precedence DAG (crewPrec sched) of active tasks in any T-stage static-write \
    synchronous CREWStage P M schedule with active work W = crewActiveWork sched. For every \
    p ≥ 1, every greedy p-processor schedule completes in at most W / p + T steps \
    (greedy_makespan_le_of_crewSchedule), and there exists a feasible p-processor schedule with \
    p * makespan ≤ W + (p - 1) * T (exists_brentSchedule_of_crewSchedule). Does not cover \
    Brent1974 Theorem 1's arithmetic-expression tree restructuring; textbook reference CLRS2009 \
    Theorem 27.1 is uninspected locally."
