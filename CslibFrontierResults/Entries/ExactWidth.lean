/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Resolution.ExactWidth
import CslibFrontier.Logics.Propositional.Resolution.OrderingPrinciple

/-!
# Collected results: exact Resolution refutation width characterizations
-/

register_result "exact-resolution-width-benchmarks" where
  title := "Exact Resolution refutation widths for PHP, EPHP, GT_n, and Count_2^{2k+1}"
  topic := "proof complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Logic.PL.CNF.refutableInWidth_pigeonhole_iff,
    Cslib.Logic.PL.CNF.refutableInWidth_pigeonholeExt_iff,
    Cslib.Logic.PL.CNF.refutableInWidth_ordering_iff,
    Cslib.Logic.PL.CNF.nonempty_duplicatorStrategy_countTwo,
    Cslib.Logic.PL.CNF.refutableInWidth_countTwo_iff
  ]
  corollaries := [
    Cslib.Logic.PL.CNF.refutableInSizeAndWidth_ordering
  ]
  review := .agentReviewed
  reviewNote := "Independent agent statement and definition audit by reviewer-t1-1c-shard7 on \
    2026-12-11 at commit 6234d7e3c2 (not human review). Library-original entry (original := true, \
    sources := []); verified CNF.RefutableInWidth, CNF.countTwo, DuplicatorStrategy, all five \
    primary theorems in Resolution/ExactWidth.lean, and refutableInSizeAndWidth_ordering in \
    Resolution/OrderingPrinciple.lean for non-vacuity, boundary sharpness, and scope accuracy."
  scope := "Library-original zero-slack exact Resolution refutation width iff characterizations \
    (measuring maximum distinct literals per proof line via CNF.RefutableInWidth) on four \
    canonical CNF families: CNF.pigeonhole m n for n < m (threshold if n = 0 then 0 else max 2 n), \
    3-CNF CNF.pigeonholeExt m n for n < m (threshold if n = 0 then 1 else max 3 n), CNF.ordering n \
    for 1 <= n (threshold if n = 1 then 0 else if n = 2 then 2 else max 3 (n - 1), via the \
    simultaneous n^3-line and sharp-width refinement refutableInSizeAndWidth_ordering in \
    Resolution/OrderingPrinciple.lean), and CNF.countTwo (2 * k + 1) (original 2k-pebble \
    Atserias–Dalmau Duplicator strategy for 1 <= k and exact width 2k for all k; countTwo 1 \
    contains the empty clause). Background context: Atserias–Dalmau (2005 UPC preprint \
    submitted.pdf SHA-256 67608688, §3 Def. 2 and Lemma 3 pp. 5-6 for the strategy-to-width \
    implication and §5 Lemma 6 pp. 7-8 for the EPHP^{n+1}_n strategy with complemented extension \
    bits; the arbitrary-pigeon generalization already lives in Resolution/PigeonholeSpace.lean), \
    Bonet–Galesi (2001 UPC copy computational_complexity.pdf SHA-256 95513169, §3 Thm. 3.1 \
    pp. 6-8 for poly-size wide GT_n refutations; their width lower bound concerns MGT_n, \
    registered in Entries/OrderingPrinciple.lean), Beame et al. (1996, §1 Def. 1.1 and §4 \
    Def. 4.1 overlapping-subset counting principle, matching countTwo at q = 2 up to edge \
    representation), and paywalled/uninspected historical references Stalmarck1996 and Ajtai1990."
