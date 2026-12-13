/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Algebraic.SubsetSum

/-! # Collected results: subset-sum degree bounds in polynomial calculus and Nullstellensatz -/

register_result "polynomial-calculus-subset-sum" where
  title := "Impagliazzo–Pudlák–Sgall: degree bounds for subset sum in polynomial calculus"
  topic := "proof complexity"
  sources := [
    { paper := ImpagliazzoPudlakSgall1999,
      theorem := "Manuscript §4 Theorem 4.2 (ECCC TR97-042 §3 Theorem 3.2) and §5 Theorem 5.1 / \
        Lemma 5.2 (ECCC TR97-042 §4)",
      locator := "Computational Complexity 8(2), 1999, 127–144; author manuscript pcalc.ps, \
        §4 Theorem 4.2, p. 10 and §5 Theorem 5.1; ECCC TR97-042, §3 Theorem 3.2, pp. 7–8, and §4" }
  ]
  theorems := [
    Cslib.Logic.PL.PC.not_refutableInDegree_subsetSumPoly,
    Cslib.Logic.PL.PC.refutableInDegree_subsetSumPoly_one
  ]
  corollaries := [
    Cslib.Logic.PL.PC.refutableInDegree_subsetSumPoly_one_iff
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet statement and source checks: upper bound checked by \
    reviewer-codex-edemaine-11365 at b60c3c2545b5e928867a9f28a727a550933b29bb against the author \
    manuscript §4, Theorem 4.2, p. 10 (pcalc.ps) and ECCC TR97-042 §3, Theorem 3.2, pp. 7–8 in \
    https://github.com/cslib-community/cslib-frontier/pull/11365#pullrequestreview-6208148576; \
    lower bound and exact threshold checked by reviewer-codex-edemaine-11358 at \
    0252ae559839469bc7044ae4c048db4af500c2de against the author manuscript §5, Theorem 5.1 and \
    Lemma 5.2 (pcalc.ps) in \
    https://github.com/cslib-community/cslib-frontier/pull/11358#pullrequestreview-6208778135."
  scope := "Polynomial calculus proofs PC.IsProof from [subsetSumPoly c m] ++ boolAxioms ι F \
    over an arbitrary field F and finite variable type ι of cardinality n: \
    (1) Lower bound (manuscript §5 Theorem 5.1, stated over ℝ in the source and extended here \
    to any field with ⌈n/2⌉! ≠ 0): PC.not_refutableInDegree_subsetSumPoly proves that for any \
    nonzero weights c_i and any m, when n ≥ 1 ([Nonempty ι]) and ⌈n/2⌉! ≠ 0 in F, there is no PC \
    refutation of degree at most ⌈n/2⌉ = (n + 1) / 2 (and hence no Nullstellensatz refutation of \
    that degree, NS.not_refutableInDegree_subsetSumPoly). \
    (2) Arbitrary-field extension of the variable-splitting upper bound (manuscript §4 \
    Theorem 4.2, ECCC TR97-042 §3 Theorem 3.2): PC.refutableInDegree_subsetSumPoly_one states the \
    unsatisfiability condition directly as ∀ j ≤ n, (j : F) ≠ m for arbitrary field elements m \
    (avoiding the literal characteristic reading that admits satisfiable instances such as \
    m = 4, n = 1 in 𝔽₃) and handles repeated roots via coprimality and degree-bounded Euclidean \
    reduction inside PC.derivable, giving a refutation of degree at most ⌈n/2⌉ + 1 (and degree 0 \
    when n = 0) over every field F. \
    (3) Exact threshold corollary: PC.refutableInDegree_subsetSumPoly_one_iff combines both \
    directions for n ≥ 1, ∀ j ≤ n, (j : F) ≠ m, and ⌈n/2⌉! ≠ 0 to pin PC refutability in \
    degree d to ⌈n/2⌉ + 1 ≤ d."

register_result "nullstellensatz-subset-sum-degree" where
  title := "Forbes–Shpilka–Tzameret–Wigderson: degree-n cube-inverse lower bound and exact n + 1 \
    static Nullstellensatz threshold for unit-weight subset sum"
  topic := "proof complexity"
  sources := [
    { paper := ForbesShpilkaTzameretWigderson2021,
      theorem := "Corollary 5.4",
      locator := "ECCC TR16-098 / arXiv:1606.05050v1, §5.2 Corollary 5.4 (p. 43; cube-inverse \
        coefficient proof provenance in Appendix B Proposition B.1 and Subclaim B.2, pp. 76–78); \
        Theory of Computing 17(10), 2021" }
  ]
  theorems := [
    Cslib.Logic.PL.Algebraic.card_le_totalDegree_of_eval_mul_subsetSumPoly_one
  ]
  corollaries := [
    Cslib.Logic.PL.NS.not_refutableInDegree_subsetSumPoly_one,
    Cslib.Logic.PL.NS.refutableInDegree_subsetSumPoly_one_iff
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet statement and source check by reviewer-codex-edemaine-11358 at \
    0252ae559839469bc7044ae4c048db4af500c2de against the 2016 FSTW preprint (arXiv:1606.05050v1) \
    §5.2 Corollary 5.4 (p. 43) and Appendix B (pp. 76–78) in \
    https://github.com/cslib-community/cslib-frontier/pull/11358#pullrequestreview-6208778135."
  scope := "Cube-inverse degree lower bound and static Nullstellensatz (Cslib.Logic.PL.NS) \
    consequences for unit-weight subset sum [subsetSumPoly (fun _ => 1) m] ++ boolAxioms ι F \
    over any field F with n! ≠ 0: \
    (1) Primary theorem (Forbes–Shpilka–Tzameret–Wigderson, ECCC TR16-098 / arXiv:1606.05050v1 \
    §5.2 Corollary 5.4, p. 43; proof provenance in Appendix B Proposition B.1 and Subclaim B.2, \
    pp. 76–78; sparsity in Corollary B.3 is not formalized): \
    Algebraic.card_le_totalDegree_of_eval_mul_subsetSumPoly_one proves n ≤ p.totalDegree for \
    every polynomial p with (m - ∑ Xᵢ) * p = 1 on {0, 1}ⁿ (including characteristic 0 and the \
    trivial n = 0 case). The unique multilinear inverse of ∑ Xᵢ - β on the cube has top \
    coefficient -n! / ∏_{j=0}^n (β - j); our opposite-sign polynomial m - ∑ Xᵢ has top subset \
    Möbius coefficient n! / (m)_{n+1} ≠ 0 (proved in Lean via finite-difference induction using \
    subsetMobius_insert, subsetMobius_sub, and descPochhammer_succ_left). \
    (2) Static NS corollaries: for n ≥ 1 ([Nonempty ι]), \
    NS.not_refutableInDegree_subsetSumPoly_one rules out any Nullstellensatz refutation of \
    degree d ≤ n for every m : F, and NS.refutableInDegree_subsetSumPoly_one_iff pairs this \
    with degree-(n + 1) Nullstellensatz completeness (NS.refutableInDegree_iff) to establish \
    NS.RefutableInDegree … d ↔ n + 1 ≤ d when ∀ j ≤ n, (j : F) ≠ m and n! ≠ 0. Under n ≥ 1, \
    ∀ j ≤ n, (j : F) ≠ m, and the respective factorial hypotheses, the exact thresholds are \
    ⌈n/2⌉ + 1 for PC and n + 1 for NS, whose ratio approaches 2 as n → ∞."
