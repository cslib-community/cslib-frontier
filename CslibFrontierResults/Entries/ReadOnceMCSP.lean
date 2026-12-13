/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.MCSP.ReadOnceBranchingProgram

/-!
# Collected results: MCSP and read-once nondeterministic branching programs
-/

register_result "glinskih-riazanov-read-once-mcsp" where
  title := "Glinskih and Riazanov: read-once nondeterministic branching programs for MCSP need \
    size N^Ω(log log N) on truth tables of length N = 2^(6n), and that is tight"
  topic := "meta-complexity"
  sources := [
    { paper := Glinskih2024, theorem := "Theorems 15, 18, 21 and 23, Lemmas 17 and 25",
      locator := "Chapter 2, Sections 2.1-2.3 (pp. 16-19), Chapter 3, Sections 3.1-3.4 \
        (pp. 20-38); https://hdl.handle.net/2144/53086" }
  ]
  theorems := [
    Cslib.BranchingPrograms.NBP.factorial_le_two_mul_size_of_forall_accepts_iff_partialMCSP,
    Cslib.BranchingPrograms.NBP.factorial_le_two_mul_size_of_forall_accepts_iff_binaryGate,
    Cslib.BranchingPrograms.NBP.factorial_le_four_mul_size_of_forall_accepts_iff_mcsp,
    Cslib.BranchingPrograms.NBP.factorial_le_four_mul_size_of_forall_accepts_iff_total_binaryGate,
    Cslib.BranchingPrograms.NBP.factorial_le_four_mul_size_of_forall_accepts_sumElim_iff_mcsp,
    Cslib.BranchingPrograms.NBP.exists_isReadOnce_accepts_iff_mcsp_linear,
    Cslib.BranchingPrograms.NBP.factorial_le_six_mul_contactNodes_of_forall_accepts_iff_partialMCSP,
    Cslib.BranchingPrograms.NBP.factorial_le_eight_mul_contactNodes_of_forall_accepts_iff_mcsp
  ]
  corollaries := [
    Cslib.BranchingPrograms.NBP.factorial_le_two_mul_size_of_forall_accepts_iff_clique,
    Cslib.BranchingPrograms.NBP.factorial_le_two_mul_size_of_forall_accepts_iff_independentSet,
    Cslib.BranchingPrograms.NBP.exists_isReadOnce_independentSet_of_forall_accepts_iff,
    Cslib.BranchingPrograms.NBP.accepts_toPartial_iff_mem_partialMCSP,
    Cslib.BranchingPrograms.NBP.accepts_toPartial_iff_mem_binaryGate,
    Cslib.BranchingPrograms.NBP.accepts_toTotal_iff_mem_mcsp,
    Cslib.BranchingPrograms.NBP.exists_isReadOnce_accepts_iff_mcsp,
    Cslib.BranchingPrograms.NBP.exists_isReadOnce_accepts_iff_partialMCSP
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (not human review) by \
    jetski-636e-rev-11541-r2, posting from the SamuelSchlesinger account, on 2026-12-06 at \
    a55146a46 of the dissertation Glinskih2024 (OpenBU, Chapter 2, Sections 2.1-2.3, pp. 16-19, \
    and Chapter 3, Sections 3.1-3.4, pp. 20-38), in \
    https://github.com/cslib-community/cslib-frontier/pull/11541#issuecomment-7456072563. The \
    LATIN 2022 proceedings paper (GlinskihRiazanov2022) was not read; it stays in the \
    bibliography and the module references but not among the sources."
  scope := "For every n at least 2 and syntactically read-once nondeterministic branching \
    programs (on every path each input is tested at most once) in the switching-network model, \
    whose size is the number of contacts: a program deciding partial MCSP on partial truth tables \
    of arity 6n with threshold 6n - 1 has n! at most twice its size, with every gate of a De \
    Morgan circuit counted (first theorem) or only its AND and OR gates (second theorem); one \
    deciding the problem on total truth tables of that arity and threshold has n! at most four \
    times its size, under either measure (third and fourth theorems), and under the first measure \
    also when it reads further inputs that some fixed setting turns into that threshold (fifth \
    theorem); and for n at least 1 some such program of size at most 2^(6n (2 clog 2 (12n) + 4)) \
    decides MCSP with every gate counted (sixth theorem). The source counts the nodes that do not \
    guess, in programs with querying and guessing nodes; those are querying programs of the \
    library with no more nodes with contacts, in which measure n! is at most six times the size \
    for partial tables and eight times for total ones (seventh and eighth theorems, with every \
    gate counted). \
    The corollaries are the steps of the source's proof: the lower bound for the graph problem \
    (Bipartite Permutation Independent Set, n! at most twice the size, Lemma 17 and Theorem 18), \
    Ilango's reduction as a substitution on the tests (Theorem 21), the passage between total and \
    partial truth tables (Theorem 23), and the upper bound for any arity and threshold, with at \
    most twice as many contacts on partial tables (Lemma 25). \
    The upper bound is not proved for the measure that counts AND and OR gates alone. Arities \
    other than multiples of six are not covered; the source's reduction does not produce them."
