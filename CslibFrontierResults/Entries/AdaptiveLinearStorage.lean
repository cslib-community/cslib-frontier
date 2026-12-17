/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.DataStructure.Linear.Adaptive
import CslibFrontier.DataStructure.Linear.RangeQueries

/-! # Collected results: adaptive queries into linear memory -/

register_result "adaptive-linear-storage-normalization" where
  title := "Exact adaptive decoding from linear memory admits a nonadaptive linear decoder"
  topic := "data structures"
  sources := [
    { paper := Ko2022,
      theorem := "Lemma 3.3",
      locator := "ECCC TR22-122, August 29, 2022: Problem 5 and Lemma 3.3, p. 9; Appendix A, \
        pp. 15–17" }
  ]
  theorems := [Cslib.DataStructure.Linear.mem_span_queriesWith,
    Cslib.DataStructure.Linear.exists_nonadaptive_linear_decoder]
  review := .agentReviewed
  reviewNote := "Source correspondence checked on December 6, 2026 by independent_review \
    (/root/independent_review), a non-authoring in-fleet agent in a separate review context. \
    Read Ko's August 29, 2022 ECCC PDF, Problem 5 and Lemma 3.3 on p. 9 and Appendix A on \
    pp. 15–17, and the actual OracleComp, interpret, queriesWith and interpret_id_congr \
    definitions. Accepted the algebraic generalization from finite coordinate spaces to \
    arbitrary vector spaces over a field and the use of each execution's probe count. \
    Agent review, not human review; the quantitative entries are not asserted to be Ko's lemma. \
    Source-check record: \
    https://github.com/cslib-community/cslib-frontier/pull/11394#issuecomment-7452512827"
  scope := "A terminating deterministic read-only OracleComp decoder reads fixed scalar \
    linear forms and exactly computes a fixed scalar linear target on every input vector. \
    On every reference execution, its queried forms span the target, and there exist fixed \
    coefficients on a finite cell set, of cardinality at most that execution's probe count, \
    that recover the target on every input. Repeated requests count toward probe length. \
    No finite field, finite-dimensionality or globally finite address-space assumption is needed. \
    Original coordinates are available only when included among the stored forms. \
    Local computation and computation of extracted coefficients are uncharged; no machine-time, \
    randomized decoder or multiphase-conjecture claim is made."

register_result "adaptive-linear-storage-success" where
  title := "Residual target cardinality bounds adaptive linear-memory success with finite advice"
  topic := "data structures"
  original := true
  theorems := [Cslib.DataStructure.Linear.card_success_mul_le,
    Cslib.DataStructure.Linear.card_success_advice_mul_le,
    Cslib.DataStructure.Linear.card_success_mul_pow_le]
  corollaries := [Cslib.DataStructure.Linear.card_blockSums_success_mul_le,
    Cslib.DataStructure.Linear.card_blockSums_success_advice_mul_le]
  scope := "Library-original statements and proofs, without a claim of publication novelty. \
    On the uniform full finite input vector space V, a deterministic decoder making at most \
    t adaptive reads of fixed linear forms succeeds on at most 1/R of inputs for positive R \
    whenever every set of at most t cells leaves at least R target changes in the image of its \
    common kernel. Arbitrary input-dependent advice in a finite alphabet H multiplies the bound \
    by at most |H|; every fixed advice value's decoder must respect the budget on every \
    input. Residual dimension r over F_q gives R = q^r. For k disjoint nonempty blocks \
    of length ell and raw-coordinate reads, R = q^(k - floor(t/ell)), with natural-number \
    subtraction. These are counting/probe bounds with arbitrary local decoding, not claims \
    about running time, promise distributions, arbitrary nonlinear stored cells, randomized \
    program semantics, or an implemented matching upper bound."
