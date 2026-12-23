/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Oracle.ParallelNP
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.ProofSystem

/-! # Collected results: gap decoding under the two-queries hypothesis -/

register_result "fortnow-two-queries-gap-decoding" where
  title := "Fortnow: under P^{NP[2]} ⊆ P^{NP[1]}, a sound NP proof system and a gap decoder"
  topic := "oracle complexity"
  sources := [
    { paper := Fortnow2026,
      theorem := "Lemma 6 (gap decoding), with Definition 5 (the proof system R) and Claim 4",
      locator := "Preprint of December 2026, Sections 2 and 3" }
  ]
  theorems := [
    Cslib.Complexity.TwoQueries.gap_decoding
  ]
  corollaries := [
    Cslib.Complexity.TwoQueries.Decomp.gap_decoding,
    Cslib.Complexity.TwoQueries.Decomp.ER_mem_NP,
    Cslib.Complexity.TwoQueries.Decomp.s_eq_false_of_mem_ER,
    Cslib.Complexity.TwoQueries.Decomp.s_eq_false_of_agr,
    Cslib.Complexity.TwoQueries.Decomp.s_sub_eq_prd,
    Cslib.Complexity.TwoQueries.Decomp.s_eq_false_of_cert,
    Cslib.Complexity.TwoQueries.Decomp.D_eq_of_gap,
    Cslib.Complexity.TwoQueries.Decomp.V_eq_of_gap,
    Cslib.Complexity.TwoQueries.Decomp.D_polyTime,
    Cslib.Complexity.TwoQueries.Decomp.V_polyTime,
    Cslib.Complexity.TwoQueries.exists_decomp,
    Cslib.Complexity.TwoQueries.exists_xor_form,
    Cslib.Complexity.exists_request_of_mem_PWithOracleQueries_one
  ]
  review := .recorded
  reviewNote := "Not yet checked against the source by a non-author. The source is an \
    unrefereed preprint of December 2026 (AI-assisted by its own account)."
  scope := "The satisfiable formulas in conjunctive normal form (encCNF '' SAT) play the role \
    of the satisfiable circuits of the paper; the argument only uses the self-reduction tree of \
    an NP-complete problem, here built from the Cook-Levin reduction of a verifier with \
    exact-length certificates (exists_isPoly). TwoQueryHypothesis is P^{NP[2]} ⊆ P^{NP[1]} for \
    that oracle, a named hypothesis of the theorem, not an assumption of the library. Under it \
    the function M of Section 3 takes the form p ⊕ s ∘ q with p and q in polynomial time \
    (exists_decomp, from the one-request normal form exists_request_of_mem_PWithOracleQueries_one \
    and exists_xor_form, the paper's equation (1)). The proof system R of Definition 5 is \
    Decomp.ER, a set in NP of unsatisfiable strings (ER_mem_NP, s_eq_false_of_mem_ER; the \
    soundness rests on Claim 4, s_eq_false_of_agr and s_sub_eq_prd). gap_decoding states \
    Lemma 6: a polynomial-time V that accepts only satisfiable strings and, for an \
    unsatisfiable string u outside ER, decides satisfiability of every string of length at \
    most |u|. The paper pads the witnesses of R to a fixed polynomial length; here ER t is the \
    set of strings with a certificate of length at most t(|u|), in NP for every polynomial t \
    (ER_mem_NP), and gap_decoding takes t from the length of the nodes of the tree \
    (exists_node_bound). The rest of the paper (Sections 4 to 7) is \
    not formalized."
